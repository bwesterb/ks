using Bits=__uint128_t;
using Tuples=std::bitset<243>;
constexpr Bits B(int i){return Bits(1)<<i;}
int low(Bits x){return uint64_t(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
using G = array<Mask,26>;
void put(G& g,int a,int b){g[a]|=bit(b);g[b]|=bit(a);}
struct Stats {
    Z rows=0,trials=0,sets=0,partial=0,clauses=0,tests=0,checked=0,deeper=0,left=0;
    void print(string id){
        cout<<id;
        for(auto t:{rows,trials,sets,partial,clauses,tests,checked,deeper,left})cout<<' '<<t;
        cout<<endl;
    }
};
struct Choices : Stars {
    Stats stat;
    Z rescued=0;
    G g{};
    // 0..7 binary leaves, 8..22 row slots, 23 and 24 labels, 25 pole.
    // K counts bases at the far ends of contacts plus the other bases
    // through the same label. The bounds apply at leaves and hit slots.
    static int base(int i){return i<8?i/2:4+(i-8)/3;}
    int K[23]{};
    bool anchor[23]{};
    int pick[5]{};
    const Row& row(int i)const{return rows[pick[i]];}
    bool relaxed(int i,int j)const{
        return !anchor[i]||!anchor[j]||K[i]+K[j]<=8;
    }
    bool frame()const{
        for(int i=0;i<23;++i)if(anchor[i]){
            if(K[i]>6)return false;
            for(Mask s=g[i]&(bit(i)-1);s;s&=s-1){
                int j=first(s);
                if(base(i)!=base(j)&&!relaxed(i,j))return false;
            }
        }
        return true;
    }
    void form(){
        g.fill(0);
        for(int i=0;i<8;++i){
            put(g,i,i^1);put(g,i,i<2*STAR?23:24);
            if(extra[i])put(g,i,first(extra[i]));
            anchor[i]=true;
        }
        for(int j=0;j<5;++j)for(int i=0;i<3;++i){
            int x=8+3*j+i;
            put(g,x,8+3*j+(i+1)%3);
            each(row(j).hits[i],[&](int a){put(g,x,a);});
            anchor[x]=row(j).hits[i]!=0;
        }
        put(g,23,25);put(g,24,25);
        for(int i=0;i<23;++i)K[i]=count(g[i])-2+(i<2*STAR?STAR-1:i<8?3-STAR:0);
    }
    set<pair<int,G>> cache;
    // Sorting only helps to find repeated graphs. Equality of full
    // adjacency matrices after a permutation certifies isomorphism.
    G key(G g,int n){
        uint64_t state[26]{},code[26]{};
        int p[26],q[26];
        for(int i=0;i<n;++i){state[i]=1; p[i]=i;}
        for(int t=0;t<6;++t){
            for(int i=0;i<n;++i){
                code[i]=state[i]*2324237332ULL;
                for(unsigned s=g[i];s;s&=s-1)code[i]+=state[__builtin_ctz(s)];
            }
            for(int i=0;i<n;++i)state[i]=(code[i]^(code[i]>>19))*10127466632017123ULL;
        }
        sort(p,p+n,[&](int i,int j){
            int a=count(g[i]),b=count(g[j]);
            return a!=b?a<b:state[i]<state[j];
        });
        for(int i=0;i<n;++i)q[p[i]]=i;
        G result{};
        for(int i=0;i<n;++i)for(unsigned s=g[p[i]];s;s&=s-1)
            result[i]|=1u<<q[__builtin_ctz(s)];
        return result;
    }
    void trial(const G& h,int n){
        ++stat.tests;
        G t=key(h,n);
        if(!cache.emplace(n,t).second)return;
        ++stat.checked;
        static cosine::Test tst;
        if(tst.refuted(n,t.data(),1))return;
        ++stat.deeper;
        for(int d:{2,4,8,16,24,34})if(tst.refuted(n,t.data(),d))return;
        ++stat.left;
        // For 056by9 use the original order of the identified slots
        // for the remaining graphs. The output shows how many enter
        // this extra test. The driver requires that all are refuted.
        if constexpr(STAR==2){
            for(int d:{48,64,96,128})if(tst.refuted(n,h.data(),d)){
                ++rescued;
                return;
            }
        }
    }
    // A formal square needs an identification of opposite slots.
    // After two identifications all slots represent distinct vertices.
    using Pre=array<Mask,26>;
    bool allowed(Mask p,Mask q)const{
        if((p|q)>=bit(23))return false;
        while(p){
            int i=first(p);p&=p-1;
            for(Mask y=q;y;y&=y-1){
                int j=first(y);
                if((i<8&&j<8)||base(i)==base(j))return false;
                for(int a=0;a<23;++a)if(base(a)==base(i))
                    for(Mask z=g[a]&(bit(23)-1);z;z&=z-1)
                        if(base(first(z))==base(j))return false;
            }
        }
        return true;
    }
    void audit(const G& h,const Pre& pre,int n){
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            Mask q=h[i]&h[j];
            if(!(q&(q-1)))continue;
            if(n==24)return;
            auto glue=[&](int a,int b){
                if(a<b)swap(a,b);
                if(!allowed(pre[a],pre[b]))return;
                auto pos=[a,b](int t){return t==a?b:t-(t>a);};
                G f{};
                Pre y{};
                for(int u=0;u<n;++u){
                    y[pos(u)]|=pre[u];
                    each(h[u]&(bit(u)-1),[&](int v){put(f,pos(u),pos(v));});
                }
                audit(f,y,n-1);
            };
            glue(i,j);glue(first(q),first(q&(q-1)));
            return;
        }
        trial(h,n);
    }
#include "four_pair_signs.hpp"

    void finish(){
        ++stat.clauses;
        for(int i=0;i<23;++i)if(K[i]==0)return;
        Pre pre{};
        for(int i=0;i<26;++i)pre[i]=bit(i);
        if(sign())audit(g,pre,26);
    }
    // A tuple is one slot per full row. Each of the 90 possible
    // contacts between rows forbids every tuple containing both slots.
    Tuples witness[40],use[15],covered[90];
    int w=0,fixed=0,u[90]{},v[90]{},num=0;
    Bits joins[243]{},incompatible[90]{},adj[15]{};
    Bits edge[15][15]{};
    void init(){
        for(int t=0;t<243;++t)for(int j=0,d=t;j<5;++j,d/=3)use[3*j+d%3].set(t);
        for(int i=0;i<15;++i)for(int j=0;j<i;++j)if(i/3!=j/3){
            u[num]=i;v[num]=j;
            auto h=covered[num]=use[i]&use[j];
            for(int t=0;t<243;++t)if(h[t])joins[t]|=B(num);
            adj[i]|=B(num);adj[j]|=B(num);edge[i][j]=edge[j][i]=B(num);
            ++num;
        }
        assert(num==90);
        for(int i=0;i<num;++i)for(int j=0;j<num;++j)
            if(u[i]/3==u[j]/3&&v[i]/3==v[j]/3)
                incompatible[i]|=B(j);
    }
    static int pop(Bits x){return count(x)+count(x>>32)+count(x>>64);}
    // Each crossing direction is an even index, each open gap an odd index.
    Mask directions[15][2]{};
    void place(){
        for(int i=0;i<15;++i)for(int k:{0,1}){
            int d=row(i/3).code[i%3][k],n=order(k);
            Mask s=0;
            if(d>=0)s=bit(2*d);
            else for(int a=0;a<8*n;++a){
                bool ok=true;
                for(int l=0;l<3;++l){
                    int b=row(i/3).code[l][k];
                    if(b<0)continue;
                    int x=abs(a-2*b);
                    if(min(x,8*n-x)<=2*n)ok=false;
                }
                if(ok)s|=bit(a);
            }
            directions[i][k]=s;
        }
    }
    // Availability tests before any choices between full rows.
    Mask hard=0,isolated=0;
    bool early(){
        Mask zero=0,one=0,two=0,three=0,four=0,binary=0;
        for(int j=0;j<5;++j){
            auto a=row(j).alive;
            Mask any=a[0]|a[1]|a[2];
            Mask many=(a[0]&a[1])|(a[1]&a[2])|(a[2]&a[0]);
            Mask pairs=many&~(a[0]&a[1]&a[2]);
            zero|=~any;
            one|=any&~many;
            four|=three&pairs;
            three|=two&pairs;
            two|=binary&pairs;
            binary|=pairs;
        }
        Mask quiet=ok&~(zero|one);
        if(quiet&~three)return false;
        hard=quiet&~four;
        isolated=0;
        if(!hard)return true;
        for(int i=0;i<15;++i){
            Mask alive=row(i/3).alive[i%3];
            if(hard&~alive){
                if(quiet&alive)return false;
                isolated|=bit(i);
            }
        }
        return count(isolated)==3;
    }
    // Necessary contacts from 056bt2 §1 and 041d.
    Bits must[260]{};
    int requests=0;
    bool force(Bits choices){
        requests=0;
        for(int j=0;j<15;++j)if(K[8+j]==0){
            if(!(adj[j]&choices))return false;
            must[requests++]=adj[j]&choices;
        }
        for(Mask t=ok;t;t&=t-1){
            Mask slots=0,binary=0,single=0;
            bool empty=false;
            for(int r=0;r<5;++r){
                Mask a=0;
                for(int i=0;i<3;++i)if(row(r).alive[i]&bit(first(t)))a|=bit(3*r+i);
                if(!a){empty=true;break;}
                if(count(a)==1)single|=a;
                if(count(a)==2)binary|=a;
                slots|=a;
            }
            if(empty||count(single)>=2)continue;
            if(!single&&count(binary)<6)return false;
            for(Mask p=single?single:slots;p;p&=p-1){
                int i=first(p);
                Bits e=0;
                for(Mask q=binary;q;q&=q-1)e|=edge[i][first(q)];
                e&=choices;
                if(!e)return false;
                must[requests++]=e;
            }
        }
        assert(requests<=260);
        return true;
    }
    // If three bases have one contact on each of the three base pairs,
    // at most one base may reuse a slot in its two contacts.
    Bits third[90][90]{};
    void prep_third(){
        for(int i=0;i<90;++i)for(int j=0;j<90;++j){
            int a=u[i],b=v[i],c=u[j],d=v[j];
            if(b/3==c/3||b/3==d/3)swap(a,b);
            if(a/3==d/3)swap(c,d);
            if(a/3!=c/3||b/3==d/3)continue;
            if(a==c){
                for(int k=0;k<3;++k)third[i][j]|=edge[b][3*(d/3)+k]|edge[d][3*(b/3)+k];
            }else third[i][j]=edge[b][d];
        }
    }
    static bool triangle(const Row& r,int a,const Row& s,int b){
        for(int i=0;i<3;++i)for(int j=0;j<3;++j)if(i==a||j==b){
            Mask u=r.hits[i],v=s.hits[j];
            if(u&v)return false;
            if(i==a&&j==b&&((((u&85u)<<1)|((u&170u)>>1))&v))return false;
        }
        return true;
    }
    int bound;
    Bits groups[10]{};
    void setup_groups(){
        for(int i=0,k=0;i<5;++i)for(int j=0;j<i;++j,++k)
            groups[k]=incompatible[low(edge[3*i][3*j])];
    }

    // live extends across all pair contexts. free avoids the current
    // contacts between rows and need not extend. Each chosen contact
    // must keep a tuple witnessing its necessity.
    void visit(Tuples live,Tuples free,Bits choices,Bits present){
        ++stat.partial;
        for(int i=0;i<fixed;++i)if((witness[i]&free).none())return;
        for(int i=fixed;i<w;++i)if(witness[i].none())return;
        Bits opts=0;
        int least=91;
        for(int j=0;j<requests;++j)if(!(present&must[j])){
            auto a=must[j]&choices;
            int k=pop(a);
            if(!k)return;
            if(k<least){least=k;opts=a;}
        }
        if(live.none()){if(!opts&&w>=bound)finish();return;}
        if(w+4<bound){
            int remaining=0,rank=91;Bits best=0;
            for(auto group:groups)if(group&choices){
                ++remaining;
                int k=pop(group&choices);
                if(k<rank){rank=k;best=group&choices;}
            }
            if(w+remaining<bound)return;
            if(w+remaining==bound&&rank<least){least=rank;opts=best;}
        }
        for(size_t t=live._Find_first();t<243;t=live._Find_next(t)){
            auto a=joins[t]&choices;
            int k=pop(a);
            if(!k)return;
            if(k<least){least=k;opts=a;}
        }
        for(;opts;opts&=opts-1){
            int e=low(opts);
            choices&=~B(e);
            int i=8+u[e],j=8+v[e];
            if((live&covered[e]).none()||(g[i]&g[j]))continue;
            put(g,i,j);++K[i];++K[j];
            if(frame()){
                Tuples old[10];
                assert(w-fixed<10);
                for(int h=fixed;h<w;++h){
                    old[h-fixed]=witness[h];
                    witness[h]&=~covered[e];
                }
                witness[w++]=live&covered[e];
                Bits next=choices&~incompatible[e];
                for(Bits seen=present;seen;seen&=seen-1)next&=~third[e][low(seen)];
                visit(live&~covered[e],free&~covered[e],next,present|B(e));
                --w;
                for(int h=fixed;h<w;++h)witness[h]=old[h-fixed];
            }
            --K[i];--K[j];g[i]^=bit(j);g[j]^=bit(i);
        }
    }
    // All projections here are oriented towards the chosen centre.
    // Codes 2d are known directions, 2d+1 the open gaps after them.
    static int det(int a,int b,int n){
        if(a==-1||b==-1)return 2;
        int d=(b-a+8*n)%(8*n);
        if(d==0||d==4*n)return (a&1)?2:0;
        return d<4*n?1:-1;
    }
    static bool apart(int a,int b,int n){
        if(a==-1||b==-1)return true;
        int d=abs(a-b);
        return min(d,8*n-d)+(a&b&1)>2*n;
    }
    static bool test_sign(int a,int b,int c,int d,int n,int x,int y){
        int l=det(a,b,n),r=det(c,d,n);
        if(!l||!r)return false;
        return l==2 || r==2 || l==r || apart(x,y,n);
    }
    static bool valid_edge(const array<int,3>& a,int i,const array<int,3>& b,int j,int n){
        if(!apart(a[i],b[j],n))return false;
        for(int p=0;p<3;++p)if(p!=i){
            // [a_p,b_j] = D_(p',j)[a_p,a_p']
            int t=3-p-i;
            if(!test_sign(a[p],b[j],a[p],a[t],n,a[t],b[j]))return false;
            for(int q=0;q<3;++q)if(q!=j){
                if(!test_sign(a[p],b[j],a[i],b[q],n,a[p],b[q]))return false;
            }
        }
        for(int q=0;q<3;++q)if(q!=j){
            int t=3-q-j;
            if(!test_sign(a[i],b[q],b[t],b[q],n,a[i],b[t]))return false;
        }
        return true;
    }
    vector<array<int,3>> codes(const Row& r,int k)const {
        int n=order(k),h=0,z=-1;
        array<int,3> a{};
        for(int i=0;i<3;++i){
            if(r.code[i][k]>=0){a[i]=2*r.code[i][k];++h;}
            else {a[i]=-1;z=i;}
        }
        if(h!=2)return {a};
        vector<array<int,3>> ans;
        for(int d=0;d<8*n;++d){
            a[z]=d;
            bool ok=true;
            for(int p=0;p<3;++p)if(p!=z)
                if(!apart(d,a[p],n)||!det(d,a[p],n))ok=false;
            if(ok)ans.push_back(a);
        }
        return ans;
    }
    vector<vector<Mask>> allowed_pair;
    void precompute(){
        int R=rows.size();
        vector<array<array<Mask,2>,3>> dir(R);
        for(int i=0;i<R;++i){
            fill_n(pick,5,i);place();
            for(int j=0;j<3;++j)for(int k:{0,1})dir[i][j][k]=directions[j][k];
        }
        allowed_pair.assign(R,vector<Mask>(R,511));
        for(int k:{0,1}){
            int n=order(k);
            vector<vector<array<int,3>>> sets;
            for(auto& r:rows)sets.push_back(codes(r,k));
            for(int r=0;r<R;++r)for(int s=0;s<R;++s){
                for(int i=0;i<3;++i)for(int j=0;j<3;++j)if(allowed_pair[r][s]&bit(3*i+j)){
                    if(k==0&&!triangle(rows[r],i,rows[s],j)){allowed_pair[r][s]^=bit(3*i+j);continue;}
                    bool seen=false;
                    auto y=dir[s][j][k];
                    for(Mask a=dir[r][i][k];a&&!seen;a&=a-1)for(Mask b=y;b;b&=b-1)
                        if(apart(first(a),first(b),n)){seen=true;break;}
                    if(!seen){allowed_pair[r][s]^=bit(3*i+j);continue;}
                    seen=false;
                    for(const auto& a:sets[r])for(const auto& b:sets[s])
                        if(valid_edge(a,i,b,j,n)){seen=true;break;}
                    if(!seen)allowed_pair[r][s]^=bit(3*i+j);
                }
            }
        }
    }
    Bits initial()const{
        Bits out=0;
        for(int i=0;i<5;++i)for(int j=0;j<i;++j){
            auto a=allowed_pair[pick[i]][pick[j]];
            for(;a;a&=a-1){
                int t=first(a);
                out |= edge[3*i+t/3][3*j+t%3];
            }
        }
        return out;
    }

    array<Tuples,8> accepted[5];
    vector<array<array<Tuples,16>,5>> ways;
    struct Cut {int occ; Mask bits;};
    void precompute_tuples(){
        for(int i=0;i<5;++i)for(int mask=0;mask<8;++mask)
            each(mask,[&](int j){accepted[i][mask]|=use[3*i+j];});
        ways.resize(rows.size());
        for(int i=0;i<int(rows.size());++i)for(int r=0;r<5;++r)for(int t=0;t<16;++t){
            int mask=0;
            for(int j=0;j<3;++j)if(rows[i].alive[j]&bit(t))mask|=bit(j);
            ways[i][r][t]=accepted[r][mask];
        }
    }
    // Record extensions with no violations and with a unique cross
    // or hit violation. The latter are necessary by minimality.
    Tuples tuples(){
        Tuples live;
        int h=c;
        Cut cut[24];int begin[6]{};
        for(int j=0;j<5;++j){
            begin[j]=h;
            for(int i=0;i<3;++i){
                Mask a=row(j).hits[i];
                each(a,[&](int p){
                    Mask rest=a^bit(p);
                    cut[h++]={3*j+i,chosen[p]&(rest?~chosen[first(rest)]:~Mask(0))};
                });
            }
        }
        begin[5]=w=fixed=h;
        fill_n(witness,h,Tuples());
        for(int t=0;t<16;++t){
            auto& a=ways[pick[0]][0][t];auto& b=ways[pick[1]][1][t];
            auto& c0=ways[pick[2]][2][t];auto& d=ways[pick[3]][3][t];auto& e=ways[pick[4]][4][t];
            auto ab=a&b,de=d&e,all=ab&c0&de;
            if(ok&bit(t)){
                live|=all;
                Tuples outside[]={b&c0&de,a&c0&de,ab&de,ab&c0&e,ab&c0&d};
                for(int j=0;j<5;++j)for(int i=begin[j];i<begin[j+1];++i)
                    if(cut[i].bits&bit(t))witness[i]|=outside[j]&use[cut[i].occ];
            }else{
                for(int i=0;i<c;++i)if(bad[i]&bit(t))witness[i]|=all;
            }
        }
        return live;
    }

    void solve(){
        if(!early())return;
        ++stat.sets;
#ifdef TRACE
        if(stat.sets%500000==0)cerr<<"progress "<<stat.sets<<" "<<stat.tests<<" "<<stat.checked<<" "<<stat.deeper<<" "<<stat.left<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
#endif

        form();
        if(!frame())return;
        Bits choices=initial();
        if(isolated)each(isolated,[&](int i){ choices&=~adj[i]; });
        if(!force(choices))return;
        Tuples live=tuples();
        for(int i=0;i<num;++i)if((live&covered[i]).none())
            choices&=~B(i);
        visit(live,Tuples().set(),choices,0);
    }
    Mask demands[10]{};
    vector<int> by_side[20],ban;
    bool valid_choices(int d)const{
        Mask all=~Mask(0);
        for(int i=0;i<d;++i)all&=row(i).total;
        for(int h=0;h<c;++h)if(!(all&bad[h]))return false;
        for(int j=0;j<d;++j){
            Mask outside=ok;
            for(int i=0;i<d;++i)if(i!=j)outside&=row(i).total;
            for(Mask h:row(j).hits)for(Mask s=h;s;s&=s-1){
                int a=first(s);
                Mask rest=h^bit(a);
                if(!(outside&chosen[a]&(rest?~chosen[first(rest)]:~Mask(0))))return false;
            }
        }
        return true;
    }
    // R[label][side] counts available repairs on the given side.
    // The thresholds and exclusions are exactly those of 056by6.
    void end(Mask met,int demand){
        for(int i=0;i<demand;++i)if(!(demands[i]&~met))return;
        int f=0;
        for(int i=0;i<4;++i){
            int p=(met>>(4*i))&15;
            if(!(p&3)||!(p&12))return;
            f+=p!=15;
        }
        if(f>2)return;
        int R[2][2]{};
        for(int i=0;i<4;++i){
            int q=(met>>(4*i))&15;
            if((q&5)!=5)++R[i>=STAR][0];
            if((q&10)!=10)++R[i>=STAR][1];
        }
        int a=R[0][0]+R[0][1],b=R[1][0]+R[1][1];
        if(STAR==3){
            if(b>1||(a&&b)||R[0][0]>1||R[0][1]>1)return;
            bound=b?24:a>=2?28:a?20:12;
        }else{
            int largest=max({R[0][0],R[0][1],R[1][0],R[1][1]});
            bound=largest>=2?29:a+b>=2?28:a+b?17:6;
        }
        int remaining=c+10;
        for(int j=0;j<5;++j)remaining+=row(j).cost;
        if(remaining<bound)return;
        ++stat.trials;
        if(!valid_choices(5))return;
        solve();
    }
    void branch(int d,Mask met,int demand,int from,int cost,int complete){
        if(d==5){
            if(demand<8 && (demands[demand]&~met))return;
            end(met,demand);
            return;
        }
        if(demand==8){
            // Two repairs cost 28 slot contacts, including at most
            // ten between full rows, by 056by6.
            for(int i=from;i<int(rows.size());++i){
                auto& r=rows[i];
                if(c+cost+(5-d)*r.cost+10<28)break;
                int flag=r.complete<0?0:1<<r.complete;
                if(flag&complete)continue;
                pick[d]=i;
                if(!valid_choices(d+1))continue;
                branch(d+1,met|r.side,demand,i,cost+r.cost,complete|flag);
            }
            return;
        }
        Mask need=demands[demand]&~met;
        if(!need){
            for(int i=from;i<int(rows.size());++i)if(!ban[i]){
                auto& r=rows[i];
                int flag=r.complete<0?0:1<<r.complete;
                if(flag&complete)continue;
                pick[d]=i;
                if(!valid_choices(d+1))continue;
                branch(d+1,met|r.side,demand,i,cost+r.cost,complete|flag);
            }
            return;
        }
        if(count(need)>4*(5-d))return;
        for(int i=0;i<4;++i)if(count(need&(15u<<(4*i)))>5-d)return;
        size_t least=rows.size()+1;
        int which=-1;
        each(need,[&](int t){
            if(by_side[t].size()<least){least=by_side[t].size();which=t;}
        });
        for(int i:by_side[which])if(!ban[i]){
            auto& r=rows[i];
            int flag=r.complete<0?0:1<<r.complete;
            if(flag&complete)continue;
            if(d==4 && (need&~r.side))continue;
            pick[d]=i;
            if(valid_choices(d+1))
                branch(d+1,met|r.side,demand,0,cost+r.cost,complete|flag);
            ban[i]=d+1;
        }
        for(int i:by_side[which])if(ban[i]==d+1)ban[i]=0;
    }
    void run(const array<int,4>& r){
        initialise(r); generate(); init(); prep_third(); setup_groups(); precompute(); precompute_tuples();
        stat.rows=rows.size();
        for(int i=0;i<8;++i)demands[i]=(bit(16)-1)^((i%2?10u:5u)<<(4*(i/2)));
        for(int i=0;i<int(rows.size());++i)
            each(rows[i].side,[&](int t){by_side[t].push_back(i);});
        ban.assign(rows.size(),0);
        for(int t=0;t<=8;++t)branch(0,side,t,0,0,0);
    }
};
