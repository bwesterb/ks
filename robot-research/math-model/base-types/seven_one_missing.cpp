// 056bp27. Two disjoint patterns with one missing contact.
#define SEVEN_PLUS_FIVE_LIBRARY
#include "seven_plus_five.cpp"

int main(){
    int id;
    assert(cin>>id && (id==1 || id==2));
    if(id==1)return verify_profile(1082,485,104,169,98);
    return verify_profile(1061,461,104,169,80);
}
