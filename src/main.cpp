#include "Analyzer.h"
#include "Evaluator.h"
#include "Expander.h"
#include "Reader.h"

#include <cctype>
#include <exception>
#include <iostream>
#include <memory>

#ifdef _WIN32
#include <io.h>
#include <stdio.h>
#else
#include <unistd.h>
#endif

namespace {
    bool is_interactive(){
#ifdef _WIN32
        return _isatty(_fileno(stdin))!=0;
#else
        return isatty(fileno(stdin))!=0;
#endif
    }

    bool skip_trivia(Reader::CharStream& input){
        while(input.peek()!=-1){
            const int c=input.peek();
            if(std::isspace(static_cast<unsigned char>(c))){
                input.get();
            }else if(c==';'){
                while(input.peek()!=-1 && input.get()!='\n'){}
            }else{
                return true;
            }
        }
        return false;
    }
}

int main(){
    // Bonus: A (proper tail recursion)
    const bool interactive=is_interactive();
    Reader::CharStream input(std::cin);
    Frame::CompileEnv compile_env;
    Expander::Expander expander;
    try{
        auto environment=Evaluator::make_global_environment(compile_env);
        while(true){
            if(interactive){
                std::cout<<"scheme> "<<std::flush;
            }
            try{
                if(!skip_trivia(input)) break;
                Datum_Utility::Datum expression=Reader::read_datum(input);
                auto expanded=expander.expand_top_level(expression);
                if(!expanded) continue;
                expander.register_aliases(compile_env);
                expression=*expanded;
                auto ast=Analyzer::analyze(expression,compile_env);
                Datum_Utility::Datum value=Evaluator::evaluate(*ast.get(),*environment,true);
                if(value.getType()!=Datum_Utility::Datum_Type::D_Void){
                    value.base->write(std::cout);
                    std::cout<<'\n';
                }
            }catch(const std::exception& e){
                std::cerr<<e.what()<<'\n';
            }
        }
    }catch(const std::exception& e){
        std::cerr<<e.what()<<'\n';
    }
    return 0;
}
