#include "Evaluator.h"
#include "Analyzer.h"
#include "Exception.h"

#include <climits>
#include <iostream>
#include <numeric>
#include <ostream>
#include <stdexcept>
#include <utility>

namespace {
    [[noreturn]] void evaluation_not_implemented()
    {
        throw std::logic_error("TODO Evaluation: evaluator is not implemented");
    }
}

namespace Evaluator {
    namespace {
        using namespace Datum_Utility;

        struct Rat{
            long long num;
            long long den;
        };

        Rat to_rat(const Datum& datum){
            if(datum.getType()==Datum_Type::D_Integer){
                auto value=std::static_pointer_cast<IntegerDatum>(datum.base);
                return {value->value,1};
            }
            if(datum.getType()==Datum_Type::D_Rational){
                auto value=std::static_pointer_cast<RationalNumberDatum>(datum.base);
                return {value->value.first,value->value.second};
            }
            throw SchemeException::Unexpected_Type("expected a number");
        }

        std::pair<long long,long long> reduce_rat(long long num,long long den){
            if(den<0){
                num=-num;
                den=-den;
            }
            long long abs_num=num<0?-num:num;
            long long g=std::gcd(abs_num,den);
            return {num/g,den/g};
        }

        Datum from_rat(long long num,long long den){
            if(den==0){
                throw SchemeException::Evaluator_Error("division by zero");
            }
            auto reduced=reduce_rat(num,den);
            num=reduced.first;
            den=reduced.second;
            if(num<INT_MIN || num>INT_MAX || den>INT_MAX){
                throw SchemeException::Evaluator_Error("number out of range");
            }
            if(den==1){
                return Datum(new IntegerDatum(static_cast<int>(num)));
            }
            return Datum(new RationalNumberDatum(
                std::make_pair(static_cast<int>(num),static_cast<int>(den))));
        }

        Datum prim_add(const std::vector<Datum>& args){
            long long num=0;
            long long den=1;
            for(const Datum& arg:args){
                Rat value=to_rat(arg);
                num=num*value.den+value.num*den;
                den=den*value.den;
                auto reduced=reduce_rat(num,den);
                num=reduced.first;
                den=reduced.second;
            }
            return from_rat(num,den);
        }

        Datum prim_sub(const std::vector<Datum>& args){
            if(args.empty()){
                throw SchemeException::Evaluator_Error("too few arguments");
            }
            Rat first=to_rat(args[0]);
            if(args.size()==1){
                return from_rat(-first.num,first.den);
            }
            long long num=first.num;
            long long den=first.den;
            for(size_t i=1;i<args.size();i++){
                Rat value=to_rat(args[i]);
                num=num*value.den-value.num*den;
                den=den*value.den;
                auto reduced=reduce_rat(num,den);
                num=reduced.first;
                den=reduced.second;
            }
            return from_rat(num,den);
        }

        Datum prim_mul(const std::vector<Datum>& args){
            long long num=1;
            long long den=1;
            for(const Datum& arg:args){
                Rat value=to_rat(arg);
                num=num*value.num;
                den=den*value.den;
                auto reduced=reduce_rat(num,den);
                num=reduced.first;
                den=reduced.second;
            }
            return from_rat(num,den);
        }

        Datum prim_div(const std::vector<Datum>& args){
            if(args.empty()){
                throw SchemeException::Evaluator_Error("too few arguments");
            }
            Rat first=to_rat(args[0]);
            if(args.size()==1){
                if(first.num==0){
                    throw SchemeException::Evaluator_Error("division by zero");
                }
                return from_rat(first.den,first.num);
            }
            long long num=first.num;
            long long den=first.den;
            for(size_t i=1;i<args.size();i++){
                Rat value=to_rat(args[i]);
                if(value.num==0){
                    throw SchemeException::Evaluator_Error("division by zero");
                }
                num=num*value.den;
                den=den*value.num;
                auto reduced=reduce_rat(num,den);
                num=reduced.first;
                den=reduced.second;
            }
            return from_rat(num,den);
        }

        Datum compare_numbers(const std::vector<Datum>& args,int operation){
            if(args.size()<2){
                throw SchemeException::Evaluator_Error("too few arguments");
            }
            Rat previous=to_rat(args[0]);
            for(size_t i=1;i<args.size();i++){
                Rat current=to_rat(args[i]);
                bool ok=false;
                if(operation==0) ok=previous.num*current.den==current.num*previous.den;
                if(operation==1) ok=previous.num*current.den<current.num*previous.den;
                if(operation==2) ok=previous.num*current.den>current.num*previous.den;
                if(operation==3) ok=previous.num*current.den<=current.num*previous.den;
                if(operation==4) ok=previous.num*current.den>=current.num*previous.den;
                if(!ok){
                    return Datum(new BooleanDatum(false));
                }
                previous=current;
            }
            return Datum(new BooleanDatum(true));
        }

        Datum prim_eq(const std::vector<Datum>& args)
        { return compare_numbers(args,0); }

        Datum prim_lt(const std::vector<Datum>& args)
        { return compare_numbers(args,1); }

        Datum prim_gt(const std::vector<Datum>& args)
        { return compare_numbers(args,2); }

        Datum prim_le(const std::vector<Datum>& args)
        { return compare_numbers(args,3); }

        Datum prim_ge(const std::vector<Datum>& args)
        { return compare_numbers(args,4); }

        void require_count(const std::vector<Datum>& args,size_t count,const char* name){
            if(args.size()!=count){
                throw SchemeException::Evaluator_Error(
                    std::string(name)+": wrong number of arguments");
            }
        }

        Datum prim_cons(const std::vector<Datum>& args){
            require_count(args,2,"cons");
            return Datum(new PairDatum(std::make_pair(args[0],args[1])));
        }

        Datum prim_car(const std::vector<Datum>& args){
            require_count(args,1,"car");
            if(args[0].getType()!=Datum_Type::D_Pair){
                throw SchemeException::Unexpected_Type("car expects a pair");
            }
            auto pair=std::static_pointer_cast<PairDatum>(args[0].base);
            return pair->value.first;
        }

        Datum prim_cdr(const std::vector<Datum>& args){
            require_count(args,1,"cdr");
            if(args[0].getType()!=Datum_Type::D_Pair){
                throw SchemeException::Unexpected_Type("cdr expects a pair");
            }
            auto pair=std::static_pointer_cast<PairDatum>(args[0].base);
            return pair->value.second;
        }

        Datum prim_list(const std::vector<Datum>& args){
            Datum result(NilAccessor::nil_datum());
            for(int i=static_cast<int>(args.size())-1;i>=0;i--){
                result=Datum(new PairDatum(std::make_pair(args[i],result)));
            }
            return result;
        }

        bool is_proper_list(const Datum& datum){
            Datum current=datum;
            while(current.getType()==Datum_Type::D_Pair){
                auto pair=std::static_pointer_cast<PairDatum>(current.base);
                current=pair->value.second;
            }
            return current.getType()==Datum_Type::D_NIL;
        }

        Datum prim_pair_p(const std::vector<Datum>& args){
            require_count(args,1,"pair?");
            return Datum(new BooleanDatum(args[0].getType()==Datum_Type::D_Pair));
        }

        Datum prim_null_p(const std::vector<Datum>& args){
            require_count(args,1,"null?");
            return Datum(new BooleanDatum(args[0].getType()==Datum_Type::D_NIL));
        }

        Datum prim_list_p(const std::vector<Datum>& args){
            require_count(args,1,"list?");
            return Datum(new BooleanDatum(is_proper_list(args[0])));
        }

        Datum prim_not(const std::vector<Datum>& args){
            require_count(args,1,"not");
            return Datum(new BooleanDatum(
                args[0].getType()==Datum_Type::D_Boolean &&
                !std::static_pointer_cast<BooleanDatum>(args[0].base)->value));
        }

        Datum prim_boolean_p(const std::vector<Datum>& args){
            require_count(args,1,"boolean?");
            return Datum(new BooleanDatum(args[0].getType()==Datum_Type::D_Boolean));
        }

        Datum prim_number_p(const std::vector<Datum>& args){
            require_count(args,1,"number?");
            return Datum(new BooleanDatum(
                args[0].getType()==Datum_Type::D_Integer ||
                args[0].getType()==Datum_Type::D_Rational));
        }

        Datum prim_symbol_p(const std::vector<Datum>& args){
            require_count(args,1,"symbol?");
            return Datum(new BooleanDatum(args[0].getType()==Datum_Type::D_Symbol));
        }

        bool eq_datum(const Datum& a,const Datum& b){
            if(a.getType()==Datum_Type::D_Integer &&
                b.getType()==Datum_Type::D_Integer){
                return std::static_pointer_cast<IntegerDatum>(a.base)->value==
                       std::static_pointer_cast<IntegerDatum>(b.base)->value;
            }
            if(a.getType()==Datum_Type::D_Boolean &&
                b.getType()==Datum_Type::D_Boolean){
                return std::static_pointer_cast<BooleanDatum>(a.base)->value==
                       std::static_pointer_cast<BooleanDatum>(b.base)->value;
            }
            if(a.getType()==Datum_Type::D_Symbol &&
                b.getType()==Datum_Type::D_Symbol){
                return std::static_pointer_cast<SymbolDatum>(a.base)->value==
                       std::static_pointer_cast<SymbolDatum>(b.base)->value;
            }
            return a.base==b.base;
        }

        bool equal_datum(const Datum& a,const Datum& b){
            bool a_number=a.getType()==Datum_Type::D_Integer ||
                          a.getType()==Datum_Type::D_Rational;
            bool b_number=b.getType()==Datum_Type::D_Integer ||
                          b.getType()==Datum_Type::D_Rational;
            if(a_number && b_number){
                Rat x=to_rat(a);
                Rat y=to_rat(b);
                return x.num*y.den==y.num*x.den;
            }
            if(a.getType()!=b.getType()){
                return false;
            }
            switch(a.getType()){
                case Datum_Type::D_Boolean:
                    return std::static_pointer_cast<BooleanDatum>(a.base)->value==
                           std::static_pointer_cast<BooleanDatum>(b.base)->value;
                case Datum_Type::D_Character:
                    return std::static_pointer_cast<CharacterDatum>(a.base)->value==
                           std::static_pointer_cast<CharacterDatum>(b.base)->value;
                case Datum_Type::D_String:
                    return std::static_pointer_cast<StringDatum>(a.base)->value==
                           std::static_pointer_cast<StringDatum>(b.base)->value;
                case Datum_Type::D_Symbol:
                    return std::static_pointer_cast<SymbolDatum>(a.base)->value==
                           std::static_pointer_cast<SymbolDatum>(b.base)->value;
                case Datum_Type::D_Pair:{
                    auto x=std::static_pointer_cast<PairDatum>(a.base);
                    auto y=std::static_pointer_cast<PairDatum>(b.base);
                    return equal_datum(x->value.first,y->value.first) &&
                           equal_datum(x->value.second,y->value.second);
                }
                case Datum_Type::D_NIL:
                    return true;
                default:
                    return a.base==b.base;
            }
        }

        Datum prim_eq_p(const std::vector<Datum>& args){
            require_count(args,2,"eq?");
            return Datum(new BooleanDatum(eq_datum(args[0],args[1])));
        }

        Datum prim_equal_p(const std::vector<Datum>& args){
            require_count(args,2,"equal?");
            return Datum(new BooleanDatum(equal_datum(args[0],args[1])));
        }

        Datum prim_write(const std::vector<Datum>& args){
            require_count(args,1,"write");
            args[0].base->write(std::cout);
            return Datum(new VoidDatum());
        }

        Datum prim_newline(const std::vector<Datum>& args){
            require_count(args,0,"newline");
            std::cout<<'\n';
            return Datum(new VoidDatum());
        }

        Datum make_primitive(const std::string& name){
            if(name=="+") return Datum(new PrimitiveProcedure(name,prim_add));
            if(name=="-") return Datum(new PrimitiveProcedure(name,prim_sub));
            if(name=="*") return Datum(new PrimitiveProcedure(name,prim_mul));
            if(name=="/") return Datum(new PrimitiveProcedure(name,prim_div));
            if(name=="=") return Datum(new PrimitiveProcedure(name,prim_eq));
            if(name=="<") return Datum(new PrimitiveProcedure(name,prim_lt));
            if(name==">") return Datum(new PrimitiveProcedure(name,prim_gt));
            if(name=="<=") return Datum(new PrimitiveProcedure(name,prim_le));
            if(name==">=") return Datum(new PrimitiveProcedure(name,prim_ge));
            if(name=="cons") return Datum(new PrimitiveProcedure(name,prim_cons));
            if(name=="car") return Datum(new PrimitiveProcedure(name,prim_car));
            if(name=="cdr") return Datum(new PrimitiveProcedure(name,prim_cdr));
            if(name=="list") return Datum(new PrimitiveProcedure(name,prim_list));
            if(name=="pair?") return Datum(new PrimitiveProcedure(name,prim_pair_p));
            if(name=="null?") return Datum(new PrimitiveProcedure(name,prim_null_p));
            if(name=="list?") return Datum(new PrimitiveProcedure(name,prim_list_p));
            if(name=="not") return Datum(new PrimitiveProcedure(name,prim_not));
            if(name=="boolean?") return Datum(new PrimitiveProcedure(name,prim_boolean_p));
            if(name=="number?") return Datum(new PrimitiveProcedure(name,prim_number_p));
            if(name=="symbol?") return Datum(new PrimitiveProcedure(name,prim_symbol_p));
            if(name=="eq?") return Datum(new PrimitiveProcedure(name,prim_eq_p));
            if(name=="equal?") return Datum(new PrimitiveProcedure(name,prim_equal_p));
            if(name=="write") return Datum(new PrimitiveProcedure(name,prim_write));
            if(name=="newline") return Datum(new PrimitiveProcedure(name,prim_newline));
            throw SchemeException::Evaluator_Error("unknown primitive: "+name);
        }
    }

    EvalResult::EvalResult(Datum value) : result(std::move(value)) {}
    EvalResult::EvalResult(TailCall call) : result(std::move(call)) {}
    EvalResult EvalResult::tail_call(Datum procedure, std::vector<Datum> arguments,
                                     std::shared_ptr<Env> environment)
    {
        return TailCall{std::move(procedure), std::move(arguments), std::move(environment)};
    }

    ProcedureDatum::ProcedureDatum(Datum_Type type) : DatumBase(type) {}
    void ProcedureDatum::write(std::ostream& output) const { output << "#<procedure>"; }

    PrimitiveProcedure::PrimitiveProcedure(
        std::string name, std::function<Datum(const std::vector<Datum>&)> function)
        : ProcedureDatum(Datum_Type::D_Primitive), name(std::move(name)),
          function(std::move(function)) {}
    EvalResult PrimitiveProcedure::apply(const std::vector<Datum>& arguments, Env& env) const
    {
        return EvalResult(function(arguments));
    }

    ClosureProcedure::ClosureProcedure(std::vector<std::string> parameters,
                                       std::optional<std::string> rest_parameter,
                                       std::vector<ASTNode> body,
                                       std::shared_ptr<Env> captured_environment)
        : ProcedureDatum(Datum_Type::D_Closure), parameters(std::move(parameters)),
          rest_parameter(std::move(rest_parameter)), body(std::move(body)),
          captured_environment(std::move(captured_environment)) {}
    EvalResult ClosureProcedure::apply(const std::vector<Datum>& arguments, Env& env) const
    {
        if(rest_parameter){
            if(arguments.size()<parameters.size()){
                throw SchemeException::Evaluator_Error("too few arguments");
            }
        }else{
            if(arguments.size()!=parameters.size()){
                throw SchemeException::Evaluator_Error("wrong number of arguments");
            }
        }
        auto frame=std::make_shared<Env>(captured_environment);
        for(size_t i=0;i<parameters.size();i++){
            frame->add(arguments[i]);
        }
        if(rest_parameter){
            Datum rest_list(NilAccessor::nil_datum());
            for(int i=static_cast<int>(arguments.size())-1;i>=static_cast<int>(parameters.size());i--){
                rest_list=Datum(new PairDatum(
                    std::make_pair(arguments[i],rest_list)));
            }
            frame->add(rest_list);
        }
        if(body.empty()){
            return EvalResult(Datum(NilAccessor::nil_datum()));
        }
        for(size_t i=0;i+1<body.size();i++){
            Evaluator::evaluate(*body[i].get(),*frame,false);
        }
        return body.back()->eval(*frame,true);
    }

    Datum evaluate(const ASTNodeBase& node, Env& env, bool tail_position)
    {
        Evaluator::EvalResult result=node.eval(env,tail_position);
        while(std::holds_alternative<TailCall>(result.result)){
            TailCall call=std::move(std::get<TailCall>(result.result));
            if(call.procedure.getType()!=Datum_Type::D_Primitive &&
                call.procedure.getType()!=Datum_Type::D_Closure){
                throw SchemeException::Evaluator_Error("attempt to call a non-procedure");
            }
            auto callable=std::static_pointer_cast<ProcedureDatum>(call.procedure.base);
            result=callable->apply(call.arguments,*call.environment);
        }
        return std::get<Datum>(result.result);
    }

    Datum apply(const Datum& procedure, const std::vector<Datum>& arguments, Env& env)
    {
        if(procedure.getType()!=Datum_Type::D_Primitive &&
            procedure.getType()!=Datum_Type::D_Closure){
            throw SchemeException::Evaluator_Error("attempt to call a non-procedure");
        }
        auto callable=std::static_pointer_cast<ProcedureDatum>(procedure.base);
        EvalResult result=callable->apply(arguments,env);
        while(std::holds_alternative<TailCall>(result.result)){
            TailCall call=std::move(std::get<TailCall>(result.result));
            if(call.procedure.getType()!=Datum_Type::D_Primitive &&
                call.procedure.getType()!=Datum_Type::D_Closure){
                throw SchemeException::Evaluator_Error("attempt to call a non-procedure");
            }
            callable=std::static_pointer_cast<ProcedureDatum>(call.procedure.base);
            result=callable->apply(call.arguments,*call.environment);
        }
        return std::get<Datum>(result.result);
    }

    std::shared_ptr<Env> make_global_environment(CompileEnv& compile_env)
    {
        auto environment=std::make_shared<Env>();
        const std::vector<std::string> primitives={
            "+","-","*","/","=","<",">","<=",">=",
            "cons","car","cdr","list","null?","pair?","list?",
            "not","boolean?","number?","symbol?","eq?","equal?",
            "write","newline"
        };
        for(const std::string& name:primitives){
            compile_env.add(name);
            environment->add(make_primitive(name));
        }
        return environment;
    }
}
