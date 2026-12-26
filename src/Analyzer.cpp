#include "Analyzer.h"
#include "Exception.h"
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>
#include <utility>

namespace AST {
    using namespace Datum_Utility;
    enum class Nodetype{
        Literal,
        Variable,
        If,
        Begin,
        Define,
        Set,
        Lambda,
        Call
    };
    class Node:public ASTNodeBase{
        public:
            Nodetype type;
            Datum literal;
            int depth=-1,index=-1;
            std::string name;
            std::vector<ASTNode> children;
            std::vector<std::string> params;
            std::optional<std::string> rest;
            explicit Node(Nodetype node_type):type(node_type),literal(NilAccessor::nil_datum()){}
            Evaluator::EvalResult eval(Frame::Env& env,bool tail_position) const override{
                switch(type){
                    case Nodetype::Literal:
                        return Evaluator::EvalResult(literal);
                    case Nodetype::Variable:
                        return Evaluator::EvalResult(env.get(depth,index));
                    case Nodetype::If:{
                        Datum test=Evaluator::evaluate(*children[0].get(),env,false);
                        bool isfalse=test.getType()==Datum_Type::D_Boolean &&
                            !std::static_pointer_cast<BooleanDatum>(test.base)->value;
                        if(!isfalse){
                            return children[1]->eval(env,tail_position);
                        }
                        if(children.size()==3){
                            return children[2]->eval(env,tail_position);
                        }
                        return Evaluator::EvalResult(Datum(new VoidDatum()));
                    }
                    case Nodetype::Begin:{  
                        if(children.empty()){
                            return Evaluator::EvalResult(Datum(NilAccessor::nil_datum()));
                        }
                        for(size_t i=0;i+1<children.size();i++){
                            Evaluator::evaluate(*children[i].get(),env,false);
                        }
                        return children.back()->eval(env,tail_position);
                    }
                    case Nodetype::Define:{
                        Datum value=Evaluator::evaluate(*children[0].get(),env,false);
                        env.add(value);
                        return Evaluator::EvalResult(Datum(new VoidDatum()));
                    }
                    case Nodetype::Set:{
                        Datum value=Evaluator::evaluate(*children[0].get(),env,false);
                        env.set(depth,index,value);
                        return Evaluator::EvalResult(Datum(new VoidDatum()));
                    }
                    case Nodetype::Lambda:{
                        auto closure=std::make_shared<Evaluator::ClosureProcedure>(
                            params,rest,children,env.shared_from_this());
                        return Evaluator::EvalResult(Datum(closure));
                    }
                    case Nodetype::Call:{
                        Datum procedure=Evaluator::evaluate(*children[0].get(),env,false);
                        std::vector<Datum> arguments;
                        for(size_t i=1;i<children.size();i++){
                            arguments.push_back(
                                Evaluator::evaluate(*children[i].get(),env,false));
                        }
                        if(tail_position){
                            return Evaluator::EvalResult::tail_call(procedure,std::move(arguments),env.shared_from_this());
                        }
                        return Evaluator::EvalResult(
                            Evaluator::apply(procedure,arguments,env));
                    }
                }
                throw SchemeException::Evaluator_Error("unknown AST node type");
            }
    };

    bool list_to_vector(const Datum& datum,std::vector<Datum>& out){
        out.clear();
        Datum current=datum;
        while(current.getType()==Datum_Type::D_Pair){
            auto pair=std::static_pointer_cast<PairDatum>(current.base);
            out.push_back(pair->value.first);
            current=pair->value.second;
        }
        return current.getType()==Datum_Type::D_NIL;
    }

    Datum make_list(const std::vector<Datum>& items){
        Datum result(NilAccessor::nil_datum());
        for(int i=static_cast<int>(items.size())-1;i>=0;i--){
            result=Datum(new PairDatum(std::make_pair(items[i],result)));
        }
        return result;
    }

    ASTNode::ASTNode(ASTNodeBase* value) : root(value) {}
    ASTNode::ASTNode(std::shared_ptr<ASTNodeBase> value) : root(std::move(value)) {}
    ASTNodeBase* ASTNode::operator->() const { return root.get(); }
    ASTNodeBase& ASTNode::operator*() const { return *root; }
    ASTNodeBase* ASTNode::get() const { return root.get(); }
}

namespace Analyzer {
    AST::ASTNode analyze(const Datum_Utility::Datum& datum, Frame::CompileEnv& environment)
    {
        using namespace Datum_Utility;
        const auto type=datum.getType();

        if(type==Datum_Type::D_Boolean || type==Datum_Type::D_Integer || type==Datum_Type::D_Rational ||
            type==Datum_Type::D_Character || type==Datum_Type::D_String){
            auto node=std::make_shared<AST::Node>(AST::Nodetype::Literal);
            node->literal=datum;
            return AST::ASTNode(node);
        }

        if(type==Datum_Type::D_Symbol){
            auto symbol=std::static_pointer_cast<SymbolDatum>(datum.base);
            const auto position=environment.resolve(symbol->value);
            if(position.first==-1){
                throw SchemeException::Analyzer_Error("unbound variable: "+symbol->value);
            }
            auto node=std::make_shared<AST::Node>(AST::Nodetype::Variable);
            node->depth=position.first;
            node->index=position.second;
            return AST::ASTNode(node);
        }

        if(type==Datum_Type::D_Pair){
            std::vector<Datum> elements;
            if(!AST::list_to_vector(datum,elements)){
                throw SchemeException::Incorrect_Form("improper list as expression");
            }
            if(elements.empty()){
                throw SchemeException::Incorrect_Form("empty application");
            }
            if(elements[0].getType()==Datum_Type::D_Symbol){
                auto head=std::static_pointer_cast<SymbolDatum>(elements[0].base)->value;
                if(head=="quote"){
                    if(elements.size()!=2){
                        throw SchemeException::Incorrect_Form("quote expects one argument");
                    }
                    auto node=std::make_shared<AST::Node>(AST::Nodetype::Literal);
                    node->literal=elements[1];
                    return AST::ASTNode(node);
                }
                if(head=="if"){
                    if(elements.size()!=3 && elements.size()!=4){
                        throw SchemeException::Incorrect_Form("if expects two or three arguments");
                    }
                    auto node=std::make_shared<AST::Node>(AST::Nodetype::If);
                    node->children.push_back(analyze(elements[1],environment));
                    node->children.push_back(analyze(elements[2],environment));
                    if(elements.size()==4){
                        node->children.push_back(analyze(elements[3],environment));
                    }
                    return AST::ASTNode(node);
                }
                if(head=="begin"){
                    if(elements.size()<2){
                        throw SchemeException::Incorrect_Form("begin expects at least one expression");
                    }
                    auto node=std::make_shared<AST::Node>(AST::Nodetype::Begin);
                    for(size_t i=1;i<elements.size();i++){
                        node->children.push_back(analyze(elements[i],environment));
                    }
                    return AST::ASTNode(node);
                }
                if(head=="set!"){
                    if(elements.size()!=3){
                        throw SchemeException::Incorrect_Form("set! expects a name and an expression");
                    }
                    if(elements[1].getType()!=Datum_Type::D_Symbol){
                        throw SchemeException::Incorrect_Form("set! target must be a symbol");
                    }
                    auto target=std::static_pointer_cast<SymbolDatum>(elements[1].base)->value;
                    const auto position=environment.resolve(target);
                    if(position.first==-1){
                        throw SchemeException::Analyzer_Error("set! to unbound variable: "+target);
                    }
                    auto node=std::make_shared<AST::Node>(AST::Nodetype::Set);
                    node->depth=position.first;
                    node->index=position.second;
                    node->children.push_back(analyze(elements[2],environment));
                    return AST::ASTNode(node);
                }
                if(head=="lambda"){
                    if(elements.size()<3){
                        throw SchemeException::Incorrect_Form("lambda needs formals and body");
                    }
                    std::vector<std::string> params;
                    std::optional<std::string> rest;
                    const Datum& formals=elements[1];
                    if(formals.getType()==Datum_Type::D_Symbol){
                        auto symbol=std::static_pointer_cast<SymbolDatum>(formals.base);
                        rest=symbol->value;
                    }
                    else if(formals.getType()==Datum_Type::D_Pair || formals.getType()==Datum_Type::D_NIL){
                        Datum current=formals;
                        while(current.getType()==Datum_Type::D_Pair){
                            auto pair=std::static_pointer_cast<PairDatum>(current.base);
                            const Datum& first=pair->value.first;
                            if(first.getType()!=Datum_Type::D_Symbol){
                                throw SchemeException::Incorrect_Form("lambda parameter must be a symbol");
                            }
                            auto symbol=std::static_pointer_cast<SymbolDatum>(first.base);
                            params.push_back(symbol->value);
                            current=pair->value.second;
                        }
                        if(current.getType()==Datum_Type::D_Symbol){
                            auto symbol=std::static_pointer_cast<SymbolDatum>(current.base);
                            rest=symbol->value;
                        }
                        else if(current.getType()!=Datum_Type::D_NIL){
                            throw SchemeException::Incorrect_Form("improper lambda parameter list");
                        }
                    }
                    else{
                        throw SchemeException::Incorrect_Form("invalid lambda parameter list");
                    }
                    std::vector<std::string> all_params=params;
                    if(rest){
                        all_params.push_back(*rest);
                    }
                    for(size_t i=0;i<all_params.size();i++){
                        for(size_t j=i+1;j<all_params.size();j++){
                            if(all_params[i]==all_params[j]){
                                throw SchemeException::Incorrect_Form("duplicate lambda parameter");
                            }
                        }
                    }
                    Frame::CompileEnv lambda_env(&environment,all_params);
                    auto node=std::make_shared<AST::Node>(AST::Nodetype::Lambda);
                    node->params=params;
                    node->rest=rest;
                    for(size_t i=2;i<elements.size();i++){
                        node->children.push_back(analyze(elements[i],lambda_env));
                    }
                    return AST::ASTNode(node);
                }
                if(head=="define"){
                    if(!environment.is_global()){
                        throw SchemeException::Incorrect_Form("define is only allowed at top level");
                    }
                    if(elements.size()<3){
                        throw SchemeException::Incorrect_Form("define needs a name and a value");
                    }
                    if(elements[1].getType()==Datum_Type::D_Symbol){
                        if(elements.size()!=3){
                            throw SchemeException::Incorrect_Form("define expects name and value");
                        }
                        auto symbol=std::static_pointer_cast<SymbolDatum>(elements[1].base);
                        const std::string name=symbol->value;
                        if(environment.resolve(name).first!=-1){
                            throw SchemeException::Double_Definition("duplicate define: "+name);
                        }
                        const auto slot=environment.add(name);
                        try{
                            AST::ASTNode initializer=analyze(elements[2],environment);
                            auto node=std::make_shared<AST::Node>(AST::Nodetype::Define);
                            node->name=name;
                            node->depth=slot.first;
                            node->index=slot.second;
                            node->children.push_back(initializer);
                            return AST::ASTNode(node);
                        }
                        catch(...){
                            environment.remove_last();
                            throw;
                        }
                    }
                    if(elements[1].getType()==Datum_Type::D_Pair){
                        auto target=std::static_pointer_cast<PairDatum>(elements[1].base);
                        if(target->value.first.getType()!=Datum_Type::D_Symbol){
                            throw SchemeException::Incorrect_Form("invalid define form");
                        }
                        auto symbol=std::static_pointer_cast<SymbolDatum>(target->value.first.base);
                        const std::string name=symbol->value;
                        if(environment.resolve(name).first!=-1){
                            throw SchemeException::Double_Definition("duplicate define: "+name);
                        }
                        const auto slot=environment.add(name);
                        try{
                            std::vector<Datum> lambda_items;
                            lambda_items.push_back(Datum(new SymbolDatum("lambda")));
                            lambda_items.push_back(target->value.second);
                            for(size_t i=2;i<elements.size();i++){
                                lambda_items.push_back(elements[i]);
                            }
                            AST::ASTNode initializer=analyze(AST::make_list(lambda_items),environment);
                            auto node=std::make_shared<AST::Node>(AST::Nodetype::Define);
                            node->name=name;
                            node->depth=slot.first;
                            node->index=slot.second;
                            node->children.push_back(initializer);
                            return AST::ASTNode(node);
                        }
                        catch(...){
                            environment.remove_last();
                            throw;
                        }
                    }
                    throw SchemeException::Incorrect_Form("invalid define form");
                }
            }
                auto node=std::make_shared<AST::Node>(AST::Nodetype::Call);
                for(const Datum& ele:elements){
                    node->children.push_back(analyze(ele,environment));
                }
                return AST::ASTNode(node);
            }
            throw SchemeException::Incorrect_Form("invalid expression");
    }
}
