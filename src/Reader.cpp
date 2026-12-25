#include "Reader.h"
#include "Exception.h"

#include <numeric>
#include <stdexcept>

namespace Lexer {
    bool validSymbol(const std::string& symbol)
    {
        if(symbol.empty()) return false;
        if(symbol=="+" || symbol=="-" || symbol=="...") return true;
        if(!CharSets::is_initial(symbol[0])) return false;
        for(size_t i=1;i<symbol.size();i++){
            char c=symbol[i];
            if(!CharSets::is_digit(c) && !CharSets::is_initial(c) && !CharSets::is_special_subsequent(c)){
                return false;
            }
        }
        return true;
    }

    bool CharSets::is_digit(char c)
    {
        return c<='9' && c>='0';
    }

    bool CharSets::is_hex_digit(char c)
    {
        return is_digit(c) || (c>='a' && c<='f') || (c>='A' && c<='F');
    }

    bool CharSets::is_initial(char c)
    {
        return (c>='A' && c<='Z') || (c>='a' && c<='z') || c=='!' || c=='&' || c=='*'
                || c=='%' || c=='$' || c=='/' || c==':' || c=='<' || c=='=' || c=='>'
                || c=='?' || c=='^' || c=='_' || c=='~';
    }

    bool CharSets::is_special_subsequent(char c)
    {
        return c=='+' || c=='-' || c=='.' || c=='@';
    }

    bool CharSets::is_peculiar_identifier(char c)
    {
        return c=='+' || c=='-';
    }

    bool CharSets::is_delimiter(char c)
    {
        return std::isspace(static_cast<unsigned char>(c)) || c=='(' || c==')' || c=='"' || c==';' || c=='\'';
    }

    int digit_value(char c){
        int digit=-1;
        if(c>='0' && c<='9') digit=c-'0';
        else if(c>='a' && c<='f') digit=c-'a'+10;
        else if(c>='A' && c<='F') digit=c-'A'+10;
        return digit;
    }

    bool digit_check(size_t radix, char c)
    {
        int digit=digit_value(c);
        return radix>=2 && radix<=16 && digit>=0 && static_cast<size_t>(digit)<radix;
    }

    std::optional<std::variant<int, std::pair<int, int>>>
    validNumber(const std::string& s)
    {
        size_t pos=0;
        int radix=10;
        bool negative=false;
        if(pos<s.size() && s[pos]=='#'){
            if(pos+1>=s.size()) return std::nullopt;
            if(s[pos+1]=='b') radix=2;
            else if(s[pos+1]=='o') radix=8;
            else if(s[pos+1]=='d') radix=10;
            else if(s[pos+1]=='x') radix=16;
            else return std::nullopt;
            pos+=2;
        }
        if(pos>=s.size()) return std::nullopt;
        if(s[pos]=='+' || s[pos]=='-'){
            if(s[pos]=='-') negative=true;
            pos++;
        }
        const long long limit=2147483648LL;
        size_t start=pos;
        long long num=0;
        while(pos<s.size() && s[pos]!='/'){
            if(!digit_check(radix,s[pos])) return std::nullopt;
            int digit=digit_value(s[pos]);
            if(num>(limit-digit)/radix) return std::nullopt;
            num=num*radix+digit;
            pos++;
        }
        if(pos==start) return std::nullopt;
        if(pos<s.size() && s[pos]=='/'){
            pos++;
            size_t start2=pos;
            long long num2=0;
            while(pos<s.size()){
                if(!digit_check(radix,s[pos])) return std::nullopt;
                int digit=digit_value(s[pos]);
                if(num2>(limit-digit)/radix) return std::nullopt;
                num2=num2*radix+digit;
                pos++;
            }
            if(pos==start2 || num2==0 || num2>=limit) return std::nullopt;
            if(negative) num=-num;
            if(num<-limit || num>=limit) return std::nullopt;
            long long absnum=num<0?-num:num;
            long long g=std::gcd(absnum,num2);
            int u=static_cast<int>(num/g);
            int d=static_cast<int>(num2/g);
            return std::variant<int,std::pair<int,int>>{
                std::in_place_type<std::pair<int,int>>,
                std::make_pair(u,d)
            };
        }
        if(negative) num=-num;
        if(num<-limit || num>=limit) return std::nullopt;
        return std::variant<int,std::pair<int,int>>{
            std::in_place_type<int>,
            static_cast<int>(num)
        };
    }
}

namespace Reader {
    using namespace Datum_Utility;
    
    namespace{
        void skiptrivia(CharStream& input){
            while(1){
                const int c=input.peek();
                if(c==-1) return;
                if(std::isspace(static_cast<unsigned char>(c))){
                    input.get();
                }
                else if(c==';'){
                    while(input.peek()!=-1 && input.get()!='\n'){}
                }
                else{
                    return;
                }
            }
        }

        bool token_end(CharStream& input){
            const int c=input.peek();
            if(c==-1) return true;
            return Lexer::CharSets::is_delimiter(static_cast<char>(c));
        }

        std::string read_token(CharStream& input){
            std::string token;
            while(!token_end(input)){
                token.push_back(static_cast<char>(input.get()));
            }
            return token;
        }

        Datum make_number(const std::variant<int, std::pair<int, int>>& number){
            if (std::holds_alternative<int>(number)) {
                return Datum(new IntegerDatum(std::get<int>(number)));
            }
            return Datum(new RationalNumberDatum(std::get<std::pair<int, int>>(number)));
        }

        Datum parse_atom_token(const std::string& token){
            auto number = Lexer::validNumber(token);
            if (number) return make_number(*number);
            if (Lexer::validSymbol(token)) {
                return Datum(new SymbolDatum(token));
            }
            throw SchemeException::Invalid_Token("invalid token: " + token);
        }

        Datum read_string(CharStream& input){
            std::string value;
            while(1){
                const int p=input.get();
                if(p==-1){
                    throw SchemeException::Reading_Error("unclosed string");
                }
                const char c=static_cast<char>(p);
                if(c=='"') break;
                if(c=='\\'){
                    const int escape=input.get();
                    if(escape==-1){
                        throw SchemeException::Reading_Error("escape at end of input");
                    }
                    const char ch=static_cast<char>(escape);
                    if(ch=='n') value.push_back('\n');
                    else if(ch=='t') value.push_back('\t');
                    else if(ch=='\\') value.push_back('\\');
                    else if(ch=='"') value.push_back('"');
                    else throw SchemeException::Invalid_Token("invalid string escape");
                }
                else value.push_back(c);
            }
            return Datum(new StringDatum(value));
        }

        Datum read_hash(CharStream& input){
            input.get();
            const int p=input.peek();
            if(p==-1) throw SchemeException::Reading_Error("unexpected end after #");
            const char c=static_cast<char>(p);
            if(c=='t' || c=='f'){
                input.get();
                if(!token_end(input)){
                    throw SchemeException::Invalid_Token("boolean must end at delimiter");
                }
                return Datum(new BooleanDatum(c=='t'));
            }
            if(c=='\\'){
                input.get();
                const int value=input.get();
                if(value==-1){
                    throw SchemeException::Reading_Error("missing character after #\\");
                }
                if(!token_end(input)){
                    throw SchemeException::Invalid_Token("character must end at delimiter");
                }
                return Datum(new CharacterDatum(static_cast<char>(value)));
            }
            if(c=='b' || c=='o' || c=='d' || c=='x'){
                std::string token="#";
                token+=read_token(input);
                auto number=Lexer::validNumber(token);
                if(!number){
                    throw SchemeException::Invalid_Token("Invalid number: "+token);
                }
                return make_number(*number);
            }
            throw SchemeException::Invalid_Token("Invalid # token");
        }
        
        Datum read_datum_impl(CharStream& input);

        Datum read_list(CharStream& input){
            std::vector<Datum> element;
            bool dot=false;
            Datum tail(NilAccessor::nil_datum());
            while(1){
                skiptrivia(input);
                const int p=input.peek();
                if(p==-1) {
                    throw SchemeException::Reading_Error("unclosed list");
                }
                if(p==')'){
                    input.get();
                    break;
                }
                if(p=='.'){
                    input.get();
                    const int next=input.peek();
                    if(next==-1 || Lexer::CharSets::is_delimiter(static_cast<char>(next))){
                        if(element.empty()){
                            throw SchemeException::Unexpected_Token("dot without proceding element");
                        }
                        dot=true;
                        tail=read_datum_impl(input);
                        skiptrivia(input);
                        if(input.peek()!=')'){
                            throw SchemeException::Unexpected_Token("dotted list has extra elements");
                        }
                        input.get();
                        break;
                    }
                    std::string token=".";
                    token+=read_token(input);
                    element.push_back(parse_atom_token(token));
                    continue;
                }
                element.push_back(read_datum_impl(input));
            }
            Datum result=dot?tail:Datum(NilAccessor::nil_datum());
            for(int i=static_cast<int>(element.size())-1;i>=0;i--){
                result=Datum(new PairDatum(std::make_pair(element[i],result)));
            }
            return result;
        }

        Datum read_datum_impl(CharStream& input){
            skiptrivia(input);
            const int p=input.peek();
            if(p==-1){
                throw SchemeException::Reading_Error("unexpected end of input");
            }
            const char c=static_cast<char>(p);
            if(c=='('){
                input.get();
                return read_list(input);
            }
            if(c==')'){
                throw SchemeException::Unexpected_Token("unexpected ')");
            }
            if(c=='\''){
                input.get();
                Datum inner=read_datum_impl(input);
                Datum quote_symbol(new SymbolDatum("quote"));
                Datum tail(new PairDatum(std::make_pair(inner,Datum(NilAccessor::nil_datum()))));
                return Datum(new PairDatum(std::make_pair(quote_symbol,tail)));
            }
            if(c=='"'){
                input.get();
                return read_string(input);
            }
            if(c=='#'){
                return read_hash(input);
            }
            return parse_atom_token(read_token(input));
        }
    }


    CharStream::CharStream(std::istream& input) : in_(input) {}

    int CharStream::peek() const
    {
        return in_.peek();
    }

    int CharStream::get()
    {
        const int character = in_.get();
        if (character == '\n') ++line_;
        return character;
    }

    Datum read_datum(CharStream& input)
    {
        return read_datum_impl(input);
    }
}
