// 056bp23. Seven disjoint frames, every pair in contact.
// Permit perpendicular triples assembled across three frames.
#define SEVEN_LIBRARY
#include "../frame-cliques/seven.cpp"

// Enumerate all consistent signs after the two gauge choices in 057f.
void all(Pattern& w, int i=0,int j=1){
    if(j==w.n){
        for(int a=0;a<j;a++)for(int b=a+1;b<j;b++)cout<<w.mat[a][b]<<' ';
        cout<<'\n';
        return;
    }
    assert(0<=i&&i<j&&j<7);
    Bits mask=i==0?root[w.type(i,j)]:~Bits(0);
    if(j==1)mask&=-mask;
    for(int k=0;k<i;k++)mask&=allowed[w.mat[k][i]][w.mat[k][j]][w.type(i,j)];
    while(mask) {
        int b=__builtin_ctz(mask);mask&=mask-1;
        w.mat[i][j]=32*w.type(i,j)+b;
        if(i+1==j)all(w,0,j+1);else all(w,i+1,j);
    }
}

struct Complete : Pattern {
    bool valid(int i)const{
        int d=n-1;
        for(int k=0;k<i;k++){
            // Two coincidences make a square. All three are allowed.
            if(same(d,i,k)+same(i,d,k)+same(k,d,i)==2)return false;
            if(!same(d,i,k))continue;
            for(int j=0;j<d;j++)
                if(j!=i&&j!=k&&same(i,d,j)&&same(j,i,k)&&same(k,j,d))return false;
        }
        return true;
    }
    void add(set<string>& out,int i=0,int next=0){
        int d=n-1;
        assert(0<=i&&i<=d&&d<7);
        if(i==d){
            if(signs())out.insert(canonical());
            return;
        }
        int limit=0;
        for(int j=0;j<d;j++)if(i!=j)limit=max(limit,slot[i][j]+1);
        for(int a=0;a<=min(limit,2);a++)for(int b=0;b<=min(next,2);b++){
            slot[i][d]=a;slot[d][i]=b;
            if(valid(i))add(out,i+1,max(next,b+1));
        }
    }
};

// Arguments 6 and 5 give the signed inputs for 056bp29 and 056bp30.
int main(int argc,char**argv){
    assert(argc==1 || (argc==2 && (string(argv[1])=="6" || string(argv[1])=="5")));
    int target=argc==1?7:argv[1][0]-'0';
    prepare();
    set<string> codes{"-00-"};
    for(int n=3;n<=target;n++){
        set<string> out;
        for(auto& c:codes){
            Complete x;
            x.n=n-1;x.decode(c);x.n=n;
            x.add(out);
        }
        cerr<<n<<' '<<out.size()<<'\n';
        codes.swap(out);
    }
    for(auto& c:codes){
        Pattern y;y.n=target;y.decode(c);
        cout<<"# "<<c<<"\n";
        all(y);
    }
}
