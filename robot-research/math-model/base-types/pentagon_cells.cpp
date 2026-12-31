// 056w. The additional test requires all three perfect-matching centres
// to block three different slots of one loose base.
#define KS_PENTAGON_LIBRARY
#include "pentagon_prices.cpp"

vector<int> survivors[2];
void test_cells(const vector<int>& ids,int u,int v,int depth) {
    Ring r=ring(u,v,1<<depth);
    ll p=S-r[0].hi,q=S-r[1].hi;
    bool possible=p+q+3*p*q/S<=S;
    int h=chain(3,r);  // only f0 is a leaf
    ll f[5];
    for(int i=0;i<5;i++) f[i]=r[i].G();
    vector<int> left;
    for(int j:ids) {
        auto &a=rows[j];
        ll win=0,marker=h;
        for(int i=0;i<5;i++) {
            win+=max(0LL,a[2+i]*f[i]/S-a[7+i]);
            marker+=a[12+i]*f[i]/S;
        }
        if(win>a[0] || (a[1]>=0 && 17*win+8*marker>a[1])) continue;
        if(depth==7) {
            survivors[0][j]=1;
            if(possible) survivors[1][j]=1;
        } else if(!survivors[0][j] || (possible && !survivors[1][j])) {
            left.push_back(j);
        }
    }
    if(!left.empty())
        for(int a:{0,1}) for(int b:{0,1})
            test_cells(left,2*u+a,2*v+b,depth+1);
}

int main() {
    m.init();
    int k;
    cin>>k;
    assert(cin && k==1523);
    rows.resize(k);
    for(auto &r:rows) for(auto &x:r) cin>>x;
    assert(cin);
    for(auto &v:survivors) v.assign(k,0);
    vector<int> ids(k);
    iota(ids.begin(),ids.end(),0);
    test_cells(ids,0,0,0);
    for(auto &v:survivors) {
        for(int x:v) cout<<x;
        cout<<"\n";
    }
}
