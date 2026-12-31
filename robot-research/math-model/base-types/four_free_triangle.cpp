// 056bp36. A triangle of missing pairs. Retain the old seven
// only if at least three bases have an unused slot.
#define main append_main
#include "contact_extension.cpp"
#undef main
int main(){
    init();
    string s;
    int kept=0;
    while(getline(cin,s)){
        Extend<7> e;
        if(!e.read(s))continue;
        int free=0;
        for(int i=0;i<7;i++){
            int t=0;
            for(int j=0;j<7;j++)if(i!=j&&e.m[i][j]<288)t|=1<<(e.m[i][j]/96);
            if(t!=7)++free;
        }
        if(free<3)continue;
        ++kept;
        e.b=6;e.active=0;
        int k=0;
        for(int i=0;i<6;i++)if(e.m[i][6]>=288)e.a=i;
        else{
            e.w[k++]=i;
            for(int j=0;j<3;j++)e.active|=1u<<e.id[3*i+j];
        }
        assert(k==5);
        e.go(0,0);
    }
    cerr<<kept<<' '<<all<<' '<<nz<<'\n';
}
