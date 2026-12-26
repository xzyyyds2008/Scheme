#include "Expander.h"
#include "Exception.h"

#include <string>
#include <unordered_map>
#include <vector>

namespace Expander {
    struct MacroRule {
        Datum_Utility::Datum pattern;
        Datum_Utility::Datum templ;
    };

    struct Macro {
        std::vector<std::string> literals;
        std::vector<MacroRule> rules;
    };

    struct Expander::Impl {
        int counter=0;
        bool definition_section=true;
        std::unordered_map<std::string,Macro> macros;
        std::unordered_map<std::string,std::string> aliases;
    };

    Expander::Expander() : impl_(std::make_unique<Impl>()) {}
    Expander::~Expander() = default;
    Expander::Expander(Expander&&) noexcept = default;
    Expander& Expander::operator=(Expander&&) noexcept = default;
}

namespace {
    using namespace Datum_Utility;

    struct Binding {
        bool repeated;
        Datum value;
        std::vector<Binding> items;

        Binding(const Datum& scalar): repeated(false), value(scalar) {}
        Binding(const std::vector<Binding>& sequence)
            : repeated(true), value(NilAccessor::nil_datum()), items(sequence) {}
    };

    using Bindings = std::unordered_map<std::string,Binding>;

    struct PatternToken {
        Datum pattern;
        bool repeated;
    };

    struct TemplateToken {
        Datum templ;
        bool repeated;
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

    Datum make_symbol(const std::string& name){
        return Datum(new SymbolDatum(name));
    }

    Datum make_bool(bool value){
        return Datum(new BooleanDatum(value));
    }

    bool symbol_occurs(const Datum& datum,const std::string& name){
        if(datum.getType()==Datum_Type::D_Symbol){
            return std::static_pointer_cast<SymbolDatum>(datum.base)->value==name;
        }
        if(datum.getType()==Datum_Type::D_Pair){
            auto pair=std::static_pointer_cast<PairDatum>(datum.base);
            return symbol_occurs(pair->value.first,name) ||
                   symbol_occurs(pair->value.second,name);
        }
        return false;
    }

    std::string fresh_name(int& counter,const Datum& context){
        std::string name;
        do{
            name="__hyg_"+std::to_string(counter++);
        }while(symbol_occurs(context,name));
        return name;
    }

    bool datum_equal(const Datum& a,const Datum& b){
        if(a.getType()!=b.getType()){
            return false;
        }
        switch(a.getType()){
            case Datum_Type::D_Boolean:
                return std::static_pointer_cast<BooleanDatum>(a.base)->value==
                       std::static_pointer_cast<BooleanDatum>(b.base)->value;
            case Datum_Type::D_Integer:
                return std::static_pointer_cast<IntegerDatum>(a.base)->value==
                       std::static_pointer_cast<IntegerDatum>(b.base)->value;
            case Datum_Type::D_Rational:
                return std::static_pointer_cast<RationalNumberDatum>(a.base)->value==
                       std::static_pointer_cast<RationalNumberDatum>(b.base)->value;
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
                return datum_equal(x->value.first,y->value.first) &&
                       datum_equal(x->value.second,y->value.second);
            }
            case Datum_Type::D_NIL:
                return true;
            default:
                return a.base==b.base;
        }
    }

    bool is_literal_name(const std::vector<std::string>& literals,const std::string& name){
        for(const std::string& literal:literals){
            if(literal==name){
                return true;
            }
        }
        return false;
    }

    bool is_ellipsis(const Datum& datum){
        return datum.getType()==Datum_Type::D_Symbol &&
               std::static_pointer_cast<SymbolDatum>(datum.base)->value=="...";
    }

    std::vector<PatternToken> parse_pattern_tokens(const std::vector<Datum>& items){
        std::vector<PatternToken> tokens;
        for(size_t i=0;i<items.size();i++){
            if(is_ellipsis(items[i])){
                throw SchemeException::Expander_Error("ellipsis without a pattern");
            }
            Datum item=items[i];
            bool repeated=false;
            if(i+1<items.size() && is_ellipsis(items[i+1])){
                repeated=true;
                i++;
            }
            tokens.push_back(PatternToken{item,repeated});
        }
        return tokens;
    }

    std::vector<TemplateToken> parse_template_tokens(const std::vector<Datum>& items){
        std::vector<TemplateToken> tokens;
        for(size_t i=0;i<items.size();i++){
            if(is_ellipsis(items[i])){
                throw SchemeException::Expander_Error("ellipsis without a template");
            }
            Datum item=items[i];
            bool repeated=false;
            if(i+1<items.size() && is_ellipsis(items[i+1])){
                repeated=true;
                i++;
            }
            tokens.push_back(TemplateToken{item,repeated});
        }
        return tokens;
    }

    void collect_pattern_variables(const Datum& pattern,
                                   const std::vector<std::string>& literals,
                                   std::vector<std::string>& out){
        if(pattern.getType()==Datum_Type::D_Symbol){
            const std::string name=
                std::static_pointer_cast<SymbolDatum>(pattern.base)->value;
            if(name=="_" || name=="..." || is_literal_name(literals,name)){
                return;
            }
            for(const std::string& existing:out){
                if(existing==name){
                    return;
                }
            }
            out.push_back(name);
            return;
        }
        if(pattern.getType()==Datum_Type::D_Pair){
            auto pair=std::static_pointer_cast<PairDatum>(pattern.base);
            collect_pattern_variables(pair->value.first,literals,out);
            collect_pattern_variables(pair->value.second,literals,out);
        }
    }

    bool match_pattern(const Datum& pattern,const Datum& input,
                       const std::vector<std::string>& literals,
                       Bindings& bindings);

    bool match_pattern_tokens(const std::vector<PatternToken>& tokens,size_t token_index,
                              const std::vector<Datum>& inputs,size_t input_index,
                              const std::vector<std::string>& literals,
                              Bindings& bindings){
        if(token_index>=tokens.size()){
            return input_index>=inputs.size();
        }
        const PatternToken& token=tokens[token_index];
        if(!token.repeated){
            if(input_index>=inputs.size()){
                return false;
            }
            Bindings next=bindings;
            if(!match_pattern(token.pattern,inputs[input_index],literals,next)){
                return false;
            }
            if(!match_pattern_tokens(tokens,token_index+1,inputs,input_index+1,literals,next)){
                return false;
            }
            bindings=std::move(next);
            return true;
        }

        const size_t remaining=inputs.size()-input_index;
        std::vector<std::string> variables;
        collect_pattern_variables(token.pattern,literals,variables);
        for(size_t count=0;count<=remaining;count++){
            Bindings next=bindings;
            std::vector<Bindings> per_item;
            bool matched=true;
            for(size_t i=0;i<count;i++){
                Bindings item_bindings;
                if(!match_pattern(token.pattern,inputs[input_index+i],literals,item_bindings)){
                    matched=false;
                    break;
                }
                per_item.push_back(item_bindings);
            }
            if(!matched){
                continue;
            }
            for(const std::string& variable:variables){
                std::vector<Binding> sequence;
                for(const Bindings& item_bindings:per_item){
                    auto found=item_bindings.find(variable);
                    if(found!=item_bindings.end()){
                        sequence.push_back(found->second);
                    }
                }
                next.insert_or_assign(variable,Binding(sequence));
            }
            if(match_pattern_tokens(tokens,token_index+1,inputs,input_index+count,literals,next)){
                bindings=std::move(next);
                return true;
            }
        }
        return false;
    }

    bool match_pattern(const Datum& pattern,const Datum& input,
                       const std::vector<std::string>& literals,
                       Bindings& bindings){
        if(pattern.getType()==Datum_Type::D_Symbol){
            const std::string name=
                std::static_pointer_cast<SymbolDatum>(pattern.base)->value;
            if(name=="_"){
                return true;
            }
            if(is_literal_name(literals,name)){
                if(input.getType()!=Datum_Type::D_Symbol){
                    return false;
                }
                return std::static_pointer_cast<SymbolDatum>(input.base)->value==name;
            }
            auto found=bindings.find(name);
            if(found!=bindings.end()){
                if(found->second.repeated){
                    return false;
                }
                return datum_equal(found->second.value,input);
            }
            bindings.emplace(name,Binding(input));
            return true;
        }
        if(pattern.getType()==Datum_Type::D_NIL){
            return input.getType()==Datum_Type::D_NIL;
        }
        if(pattern.getType()==Datum_Type::D_Pair){
            std::vector<Datum> pattern_items;
            if(list_to_vector(pattern,pattern_items)){
                std::vector<Datum> input_items;
                if(!list_to_vector(input,input_items)){
                    return false;
                }
                std::vector<PatternToken> tokens=parse_pattern_tokens(pattern_items);
                Bindings next=bindings;
                if(!match_pattern_tokens(tokens,0,input_items,0,literals,next)){
                    return false;
                }
                bindings=std::move(next);
                return true;
            }
            if(input.getType()!=Datum_Type::D_Pair){
                return false;
            }
            auto p=std::static_pointer_cast<PairDatum>(pattern.base);
            auto i=std::static_pointer_cast<PairDatum>(input.base);
            Bindings next=bindings;
            if(!match_pattern(p->value.first,i->value.first,literals,next)){
                return false;
            }
            if(!match_pattern(p->value.second,i->value.second,literals,next)){
                return false;
            }
            bindings=std::move(next);
            return true;
        }
        return datum_equal(pattern,input);
    }

    const Binding* resolve_binding(const Binding& binding,const std::vector<size_t>& path){
        const Binding* current=&binding;
        for(size_t index:path){
            if(!current->repeated || index>=current->items.size()){
                return nullptr;
            }
            current=&current->items[index];
        }
        return current;
    }

    bool find_repeat_count(const Datum& templ,const Bindings& bindings,
                           const std::vector<size_t>& path,size_t& count){
        if(templ.getType()==Datum_Type::D_Symbol){
            const std::string name=
                std::static_pointer_cast<SymbolDatum>(templ.base)->value;
            auto found=bindings.find(name);
            if(found==bindings.end()){
                return false;
            }
            const Binding* binding=resolve_binding(found->second,path);
            if(binding && binding->repeated){
                count=binding->items.size();
                return true;
            }
            return false;
        }
        if(templ.getType()==Datum_Type::D_Pair){
            auto pair=std::static_pointer_cast<PairDatum>(templ.base);
            if(find_repeat_count(pair->value.first,bindings,path,count)){
                return true;
            }
            return find_repeat_count(pair->value.second,bindings,path,count);
        }
        return false;
    }

    bool is_protected_identifier(const std::string& name,
                                 const std::unordered_map<std::string,Expander::Macro>& macros){
        static const std::vector<std::string> keywords{
            "quote","if","begin","define","set!","lambda","let","letrec",
            "cond","and","or","else","=>","_","..."
        };
        if(macros.count(name)){
            return true;
        }
        for(const std::string& keyword:keywords){
            if(keyword==name){
                return true;
            }
        }
        return false;
    }

    Datum instantiate_template(const Datum& templ,const Bindings& bindings,
                               const std::vector<size_t>& path,int& counter,
                               const Datum& context,
                               const std::unordered_map<std::string,Expander::Macro>& macros,
                               std::unordered_map<std::string,std::string>& renames,
                               std::unordered_map<std::string,std::string>& aliases,
                               bool quoted=false){
        if(templ.getType()==Datum_Type::D_Symbol){
            const std::string name=
                std::static_pointer_cast<SymbolDatum>(templ.base)->value;
            auto found=bindings.find(name);
            if(found!=bindings.end()){
                const Binding* binding=resolve_binding(found->second,path);
                if(!binding || binding->repeated){
                    throw SchemeException::Expander_Error("template ellipsis mismatch");
                }
                return binding->value;
            }
            if(quoted || is_protected_identifier(name,macros)){
                return templ;
            }
            auto renamed=renames.find(name);
            if(renamed!=renames.end()){
                return make_symbol(renamed->second);
            }
            const std::string fresh=fresh_name(counter,context);
            renames.emplace(name,fresh);
            aliases.emplace(fresh,name);
            return make_symbol(fresh);
        }
        if(templ.getType()==Datum_Type::D_Pair){
            std::vector<Datum> template_items;
            if(list_to_vector(templ,template_items)){
                std::vector<TemplateToken> tokens=parse_template_tokens(template_items);
                bool child_quoted=quoted;
                if(!quoted && !template_items.empty()){
                    const Datum& first=template_items[0];
                    if(first.getType()==Datum_Type::D_Symbol &&
                       std::static_pointer_cast<SymbolDatum>(first.base)->value=="quote"){
                        child_quoted=true;
                    }
                }
                std::vector<Datum> result;
                for(const TemplateToken& token:tokens){
                    if(!token.repeated){
                        result.push_back(instantiate_template(
                            token.templ,bindings,path,counter,context,macros,renames,aliases,child_quoted));
                        continue;
                    }
                    size_t count=0;
                    if(!find_repeat_count(token.templ,bindings,path,count)){
                        count=0;
                    }
                    for(size_t i=0;i<count;i++){
                        std::vector<size_t> next_path=path;
                        next_path.push_back(i);
                        result.push_back(instantiate_template(
                            token.templ,bindings,next_path,counter,context,macros,renames,aliases,child_quoted));
                    }
                }
                return make_list(result);
            }
            auto pair=std::static_pointer_cast<PairDatum>(templ.base);
            Datum first=instantiate_template(
                pair->value.first,bindings,path,counter,context,macros,renames,aliases,quoted);
            Datum second=instantiate_template(
                pair->value.second,bindings,path,counter,context,macros,renames,aliases,quoted);
            return Datum(new PairDatum(std::make_pair(first,second)));
        }
        return templ;
    }

    bool is_define_syntax(const Datum& datum){
        if(datum.getType()!=Datum_Type::D_Pair){
            return false;
        }
        auto pair=std::static_pointer_cast<PairDatum>(datum.base);
        if(pair->value.first.getType()!=Datum_Type::D_Symbol){
            return false;
        }
        return std::static_pointer_cast<SymbolDatum>(pair->value.first.base)->value=="define-syntax";
    }

    void parse_macro(const Datum& datum,std::unordered_map<std::string,Expander::Macro>& macros){
        std::vector<Datum> form;
        if(!list_to_vector(datum,form) || form.size()!=3){
            throw SchemeException::Expander_Error("invalid define-syntax form");
        }
        if(!is_define_syntax(datum)){
            throw SchemeException::Expander_Error("invalid define-syntax form");
        }
        if(form[1].getType()!=Datum_Type::D_Symbol){
            throw SchemeException::Expander_Error("macro name must be a symbol");
        }
        const std::string name=std::static_pointer_cast<SymbolDatum>(form[1].base)->value;

        std::vector<Datum> transformer;
        if(form[2].getType()!=Datum_Type::D_Pair ||
           !list_to_vector(form[2],transformer) || transformer.size()<2){
            throw SchemeException::Expander_Error("invalid syntax-rules form");
        }
        if(transformer[0].getType()!=Datum_Type::D_Symbol ||
           std::static_pointer_cast<SymbolDatum>(transformer[0].base)->value!="syntax-rules"){
            throw SchemeException::Expander_Error("expected syntax-rules");
        }

        std::vector<Datum> literal_items;
        if(!list_to_vector(transformer[1],literal_items)){
            throw SchemeException::Expander_Error("invalid literal list");
        }
        Expander::Macro macro;
        for(const Datum& literal_item:literal_items){
            if(literal_item.getType()!=Datum_Type::D_Symbol){
                throw SchemeException::Expander_Error("literal must be a symbol");
            }
            macro.literals.push_back(
                std::static_pointer_cast<SymbolDatum>(literal_item.base)->value);
        }
        for(size_t i=2;i<transformer.size();i++){
            std::vector<Datum> rule;
            if(!list_to_vector(transformer[i],rule) || rule.size()!=2){
                throw SchemeException::Expander_Error("invalid syntax-rules rule");
            }
            macro.rules.push_back(Expander::MacroRule{rule[0],rule[1]});
        }
        macros[name]=macro;
    }

    void parse_bindings(const Datum& bindings,std::vector<std::string>& names,
                        std::vector<Datum>& inits){
        std::vector<Datum> entries;
        if(!list_to_vector(bindings,entries)){
            throw SchemeException::Expander_Error("invalid bindings");
        }
        for(const Datum& entry:entries){
            std::vector<Datum> parts;
            if(!list_to_vector(entry,parts) || parts.size()!=2){
                throw SchemeException::Expander_Error("invalid binding");
            }
            if(parts[0].getType()!=Datum_Type::D_Symbol){
                throw SchemeException::Expander_Error("binding name must be a symbol");
            }
            const std::string name=std::static_pointer_cast<SymbolDatum>(parts[0].base)->value;
            for(const std::string& existing:names){
                if(existing==name){
                    throw SchemeException::Expander_Error("duplicate binding");
                }
            }
            names.push_back(name);
            inits.push_back(parts[1]);
        }
    }

    Datum expand_let(const std::vector<Datum>& elements){
        if(elements.size()<3){
            throw SchemeException::Expander_Error("let needs bindings and body");
        }
        std::vector<std::string> names;
        std::vector<Datum> inits;
        parse_bindings(elements[1],names,inits);

        std::vector<Datum> formals;
        for(const std::string& name:names){
            formals.push_back(make_symbol(name));
        }

        std::vector<Datum> lambda_items;
        lambda_items.push_back(make_symbol("lambda"));
        lambda_items.push_back(make_list(formals));
        for(size_t i=2;i<elements.size();i++){
            lambda_items.push_back(elements[i]);
        }

        std::vector<Datum> call_items;
        call_items.push_back(make_list(lambda_items));
        for(const Datum& init:inits){
            call_items.push_back(init);
        }
        return make_list(call_items);
    }

    Datum expand_letrec(const std::vector<Datum>& elements){
        if(elements.size()<3){
            throw SchemeException::Expander_Error("letrec needs bindings and body");
        }
        std::vector<std::string> names;
        std::vector<Datum> inits;
        parse_bindings(elements[1],names,inits);

        std::vector<Datum> bindings;
        for(const std::string& name:names){
            std::vector<Datum> binding;
            binding.push_back(make_symbol(name));
            binding.push_back(make_bool(false));
            bindings.push_back(make_list(binding));
        }

        std::vector<Datum> let_items;
        let_items.push_back(make_symbol("let"));
        let_items.push_back(make_list(bindings));

        for(size_t i=0;i<names.size();i++){
            std::vector<Datum> set_items;
            set_items.push_back(make_symbol("set!"));
            set_items.push_back(make_symbol(names[i]));
            set_items.push_back(inits[i]);
            let_items.push_back(make_list(set_items));
        }
        for(size_t i=2;i<elements.size();i++){
            let_items.push_back(elements[i]);
        }
        return make_list(let_items);
    }

    Datum make_cond_empty(){
        std::vector<Datum> items;
        items.push_back(make_symbol("if"));
        items.push_back(make_bool(false));
        items.push_back(make_bool(false));
        return make_list(items);
    }

    Datum expand_cond_clauses(const std::vector<Datum>& elements,size_t index,
                              int& counter,const Datum& context){
        if(index>=elements.size()){
            return make_cond_empty();
        }

        std::vector<Datum> clause;
        if(!list_to_vector(elements[index],clause) || clause.empty()){
            throw SchemeException::Expander_Error("invalid cond clause");
        }

        const bool has_test_symbol=clause[0].getType()==Datum_Type::D_Symbol;
        const std::string first_name=has_test_symbol
            ? std::static_pointer_cast<SymbolDatum>(clause[0].base)->value
            : "";

        if(has_test_symbol && first_name=="else"){
            if(index+1!=elements.size()){
                throw SchemeException::Expander_Error("else must be the last cond clause");
            }
            if(clause.size()<2){
                throw SchemeException::Expander_Error("else clause needs an expression");
            }
            std::vector<Datum> begin_items;
            begin_items.push_back(make_symbol("begin"));
            for(size_t i=1;i<clause.size();i++){
                begin_items.push_back(clause[i]);
            }
            return make_list(begin_items);
        }

        const bool arrow=clause.size()>=2 &&
            clause[1].getType()==Datum_Type::D_Symbol &&
            std::static_pointer_cast<SymbolDatum>(clause[1].base)->value=="=>";

        if(arrow){
            if(clause.size()!=3){
                throw SchemeException::Expander_Error("=> clause needs exactly one procedure");
            }
            const std::string temp=fresh_name(counter,context);
            std::vector<Datum> proc_call;
            proc_call.push_back(clause[2]);
            proc_call.push_back(make_symbol(temp));
            std::vector<Datum> if_items;
            if_items.push_back(make_symbol("if"));
            if_items.push_back(make_symbol(temp));
            if_items.push_back(make_list(proc_call));
            if_items.push_back(expand_cond_clauses(elements,index+1,counter,context));

            std::vector<Datum> formals;
            formals.push_back(make_symbol(temp));
            std::vector<Datum> lambda_items;
            lambda_items.push_back(make_symbol("lambda"));
            lambda_items.push_back(make_list(formals));
            lambda_items.push_back(make_list(if_items));

            std::vector<Datum> call_items;
            call_items.push_back(make_list(lambda_items));
            call_items.push_back(clause[0]);
            return make_list(call_items);
        }

        if(clause.size()==1){
            const std::string temp=fresh_name(counter,context);
            std::vector<Datum> if_items;
            if_items.push_back(make_symbol("if"));
            if_items.push_back(make_symbol(temp));
            if_items.push_back(make_symbol(temp));
            if_items.push_back(expand_cond_clauses(elements,index+1,counter,context));

            std::vector<Datum> formals;
            formals.push_back(make_symbol(temp));
            std::vector<Datum> lambda_items;
            lambda_items.push_back(make_symbol("lambda"));
            lambda_items.push_back(make_list(formals));
            lambda_items.push_back(make_list(if_items));

            std::vector<Datum> call_items;
            call_items.push_back(make_list(lambda_items));
            call_items.push_back(clause[0]);
            return make_list(call_items);
        }

        std::vector<Datum> begin_items;
        begin_items.push_back(make_symbol("begin"));
        for(size_t i=1;i<clause.size();i++){
            begin_items.push_back(clause[i]);
        }

        std::vector<Datum> if_items;
        if_items.push_back(make_symbol("if"));
        if_items.push_back(clause[0]);
        if_items.push_back(make_list(begin_items));
        if_items.push_back(expand_cond_clauses(elements,index+1,counter,context));
        return make_list(if_items);
    }

    Datum expand_cond(const std::vector<Datum>& elements,int& counter,const Datum& context){
        return expand_cond_clauses(elements,1,counter,context);
    }

    Datum expand_and(const std::vector<Datum>& elements){
        if(elements.size()==1){
            return make_bool(true);
        }
        if(elements.size()==2){
            return elements[1];
        }
        std::vector<Datum> and_rest;
        and_rest.push_back(make_symbol("and"));
        for(size_t i=2;i<elements.size();i++){
            and_rest.push_back(elements[i]);
        }
        std::vector<Datum> if_items;
        if_items.push_back(make_symbol("if"));
        if_items.push_back(elements[1]);
        if_items.push_back(make_list(and_rest));
        if_items.push_back(make_bool(false));
        return make_list(if_items);
    }

    Datum expand_or(const std::vector<Datum>& elements,int& counter,const Datum& context){
        if(elements.size()==1){
            return make_bool(false);
        }
        if(elements.size()==2){
            return elements[1];
        }
        const std::string temp=fresh_name(counter,context);
        std::vector<Datum> or_rest;
        or_rest.push_back(make_symbol("or"));
        for(size_t i=2;i<elements.size();i++){
            or_rest.push_back(elements[i]);
        }
        std::vector<Datum> if_items;
        if_items.push_back(make_symbol("if"));
        if_items.push_back(make_symbol(temp));
        if_items.push_back(make_symbol(temp));
        if_items.push_back(make_list(or_rest));

        std::vector<Datum> formals;
        formals.push_back(make_symbol(temp));
        std::vector<Datum> lambda_items;
        lambda_items.push_back(make_symbol("lambda"));
        lambda_items.push_back(make_list(formals));
        lambda_items.push_back(make_list(if_items));

        std::vector<Datum> call_items;
        call_items.push_back(make_list(lambda_items));
        call_items.push_back(elements[1]);
        return make_list(call_items);
    }

    Datum expand_expr(const Datum& datum,int& counter,
                      const std::unordered_map<std::string,Expander::Macro>& macros,
                      std::unordered_map<std::string,std::string>& aliases);

    Datum expand_macro(const std::vector<Datum>& elements,const std::string& name,
                       const Expander::Macro& macro,int& counter,
                       const std::unordered_map<std::string,Expander::Macro>& macros,
                       std::unordered_map<std::string,std::string>& aliases){
        Datum call=make_list(elements);
        for(const Expander::MacroRule& rule:macro.rules){
            Bindings bindings;
            std::vector<std::string> literals=macro.literals;
            literals.push_back(name);
            if(match_pattern(rule.pattern,call,literals,bindings)){
                std::vector<size_t> path;
                std::unordered_map<std::string,std::string> renames;
                Datum result=instantiate_template(
                    rule.templ,bindings,path,counter,call,macros,renames,aliases);
                return expand_expr(result,counter,macros,aliases);
            }
        }
        throw SchemeException::Expander_Error("no matching macro rule");
    }

    Datum expand_expr(const Datum& datum,int& counter,
                      const std::unordered_map<std::string,Expander::Macro>& macros,
                      std::unordered_map<std::string,std::string>& aliases){
        if(datum.getType()!=Datum_Type::D_Pair){
            return datum;
        }
        std::vector<Datum> elements;
        if(!list_to_vector(datum,elements)){
            return datum;
        }
        if(elements.empty()){
            return datum;
        }

        bool head_symbol=elements[0].getType()==Datum_Type::D_Symbol;
        std::string head;
        if(head_symbol){
            head=std::static_pointer_cast<SymbolDatum>(elements[0].base)->value;
        }

        if(head_symbol && head=="quote"){
            return datum;
        }
        if(head_symbol && macros.count(head)){
            return expand_macro(elements,head,macros.at(head),counter,macros,aliases);
        }
        if(head_symbol && head=="let"){
            return expand_expr(expand_let(elements),counter,macros,aliases);
        }
        if(head_symbol && head=="letrec"){
            return expand_expr(expand_letrec(elements),counter,macros,aliases);
        }
        if(head_symbol && head=="cond"){
            return expand_expr(expand_cond(elements,counter,datum),counter,macros,aliases);
        }
        if(head_symbol && head=="and"){
            return expand_expr(expand_and(elements),counter,macros,aliases);
        }
        if(head_symbol && head=="or"){
            return expand_expr(expand_or(elements,counter,datum),counter,macros,aliases);
        }
        if(head_symbol && head=="lambda"){
            for(size_t i=2;i<elements.size();i++){
                elements[i]=expand_expr(elements[i],counter,macros,aliases);
            }
            return make_list(elements);
        }
        if(head_symbol && head=="define"){
            for(size_t i=2;i<elements.size();i++){
                elements[i]=expand_expr(elements[i],counter,macros,aliases);
            }
            return make_list(elements);
        }
        if(head_symbol && head=="if"){
            for(size_t i=1;i<elements.size();i++){
                elements[i]=expand_expr(elements[i],counter,macros,aliases);
            }
            return make_list(elements);
        }
        if(head_symbol && head=="begin"){
            for(size_t i=1;i<elements.size();i++){
                elements[i]=expand_expr(elements[i],counter,macros,aliases);
            }
            return make_list(elements);
        }
        if(head_symbol && head=="set!"){
            if(elements.size()>2){
                elements[2]=expand_expr(elements[2],counter,macros,aliases);
            }
            return make_list(elements);
        }

        for(size_t i=0;i<elements.size();i++){
            elements[i]=expand_expr(elements[i],counter,macros,aliases);
        }
        return make_list(elements);
    }
}

namespace Expander {
    std::optional<Datum_Utility::Datum>
    Expander::expand_top_level(const Datum_Utility::Datum& datum)
    {
        if(is_define_syntax(datum)){
            if(!impl_->definition_section){
                throw SchemeException::Expander_Error("define-syntax after an expression");
            }
            parse_macro(datum,impl_->macros);
            return std::nullopt;
        }
        impl_->definition_section=false;
        return expand_expr(datum,impl_->counter,impl_->macros,impl_->aliases);
    }

    void Expander::register_aliases(Frame::CompileEnv& compile_env) const
    {
        for(const auto& entry:impl_->aliases){
            compile_env.add_alias(entry.first,entry.second);
        }
    }
}
