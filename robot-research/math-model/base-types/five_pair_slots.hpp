using Bits=__uint128_t;
constexpr Bits B(int i){return Bits(1)<<i;}
int low(Bits x){return uint64_t(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
using G = array<Mask,25>;
void put(G& g,int a,int b){g[a]|=bit(b);g[b]|=bit(a);}
struct Stats {
    Z rows=0,trials=0,sets=0,partial=0,clauses=0,tests=0,depth2=0,depth4=0,depth8=0,depth16=0,left=0;
    void print(string id,bool sixth=false){
        cout<<id;
        for(auto t:{rows,trials,sets,partial,clauses,tests,depth2,depth4})cout<<' '<<t;
        if(sixth)cout<<' '<<depth8<<' '<<depth16;
        cout<<' '<<left<<endl;
    }
};
template<bool sixth=false>
struct Choices : Stars {
    // When sixth is true, label is the occurrence of C in its row.
    int label=-1;
    Stats stat;
    G g{};
    // Each formal vertex 0..21 is a leaf or a full slot.
    static int base(int i){return i<10?i/2:5+(i-10)/3;}
    int K[22]{};
    bool anchor[22]{};
    int pick[4]{};
    const Row& row(int i)const{return rows[pick[i]];}
    bool frame()const{
        for(int i=0;i<22;++i)if(anchor[i]){
            if(K[i]>6)return false;
            for(Mask s=g[i]&(bit(i)-1);s;s&=s-1){
                int j=first(s);
                if(base(i)==base(j)||!anchor[j])continue;
                if(K[i]+K[j]>8+count(g[i]&g[j]))return false;
            }
        }
        return true;
    }
    void form(){
        g.fill(0);
        for(int i=0;i<10;++i){
            put(g,i,i^1);put(g,i,i<6?22:23);
            if(extra[i])put(g,i,first(extra[i]));
            anchor[i]=true;
        }
        for(int j=0;j<4;++j)for(int i=0;i<3;++i){
            int x=10+3*j+i;
            put(g,x,10+3*j+(i+1)%3);
            each(row(j).hits[i],[&](int a){put(g,x,a);});
            anchor[x]=row(j).hits[i]!=0;
        }
        if constexpr(sixth){
            put(g,label,24);
            for(int i=10;i<22;++i)if(base(i)==base(label)&&i!=label)anchor[i]=true;
        }
        put(g,22,24);put(g,23,24);
        for(int i=0;i<22;++i)K[i]=count(g[i])-2+(i<6?2:i<10?1:0);
    }
    void trial(const G& h,int n){
        ++stat.tests;
        static cosine::Test tst;
        if(tst.refuted(n,h.data(),1))return;
        ++stat.depth2;
        if(tst.refuted(n,h.data(),2))return;
        ++stat.depth4;
        if(tst.refuted(n,h.data(),4))return;
        if constexpr(sixth){
            ++stat.depth8;
            if(tst.refuted(n,h.data(),8))return;
            ++stat.depth16;
            if(tst.refuted(n,h.data(),16))return;
        }
        ++stat.left;
    }
    // A formal square needs an identification of opposite slots.
    // The limit is three identifications for five pairs, four for six.
    using Pre=array<Mask,25>;
    bool allowed(Mask p,Mask q)const{
        if((p|q)>=bit(22))return false;
        if constexpr(sixth)if((p|q)&bit(label))return false;
        auto leaf=[&](int i){return i<10||(sixth&&base(i)==base(label));};
        while(p){
            int i=first(p);p&=p-1;
            for(Mask y=q;y;y&=y-1){
                int j=first(y);
                if((leaf(i)&&leaf(j))||base(i)==base(j))return false;
                for(int a=0;a<22;++a)if(base(a)==base(i))
                    for(Mask z=g[a]&(bit(22)-1);z;z&=z-1)
                        if(base(first(z))==base(j))return false;
            }
        }
        return true;
    }
    void audit(const G& h,const Pre& pre,int n){
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            Mask q=h[i]&h[j];
            if(!(q&(q-1)))continue;
            if(n==(sixth?21:22))return;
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
    void finish(){
        ++stat.clauses;
        for(int i=0;i<22;++i)if(K[i]==0)return;
        Pre pre{};
        for(int i=0;i<25;++i)pre[i]=bit(i);
        audit(g,pre,25);
    }
    // A row of four slot choices is live when it extends across all
    // five pair contexts. witness[e] records the rows enabled by
    // deleting just e among the initial cross and leaf contacts.
    Bits witness[32]{},use[12]{},covered[54]{};
    int w=0,fixed=0,u[54]{},v[54]{},num=0;
    uint64_t joins[81]{},incompatible[54]{},adj[12]{};
    void init(){
        for(int t=0;t<81;++t)for(int j=0,d=t;j<4;++j,d/=3)use[3*j+d%3]|=B(t);
        for(int i=0;i<12;++i)for(int j=0;j<i;++j)if(i/3!=j/3){
            u[num]=i;v[num]=j;
            Bits h=covered[num]=use[i]&use[j];
            for(;h;h&=h-1)joins[low(h)]|=uint64_t(1)<<num;
            adj[i]|=uint64_t(1)<<num;adj[j]|=uint64_t(1)<<num;
            ++num;
        }
        assert(num==54);
        for(int i=0;i<num;++i)for(int j=0;j<num;++j)
            if(u[i]/3==u[j]/3&&v[i]/3==v[j]/3)
                incompatible[i]|=uint64_t(1)<<j;
    }
    // Each crossing direction is an even index, each open gap an odd index.
    Mask directions[12][2]{};
    void place(){
        for(int i=0;i<12;++i)for(int k:{0,1}){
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
    bool angle(int i,int j)const{
        for(int k:{0,1}){
            int n=order(k);
            bool exists=false;
            for(Mask a=directions[i][k];a&&!exists;a&=a-1)
                for(Mask b=directions[j][k];b;b&=b-1){
                    int x=abs(first(a)-first(b));
                    if(min(x,8*n-x)+(first(a)&first(b)&1)>2*n){exists=true;break;}
                }
            if(!exists)return false;
        }
        return true;
    }
    void visit(Bits live,Bits free,uint64_t choices){
        ++stat.partial;
        for(int i=0;i<fixed;++i)if(!(witness[i]&free))return;
        for(int i=fixed;i<w;++i)if(!witness[i])return;
        if(!live){finish();return;}
        uint64_t opts=0;
        int least=55;
        for(Bits t=live;t;t&=t-1){
            auto a=joins[low(t)]&choices;
            int k=__builtin_popcountll(a);
            if(!k)return;
            if(k<least){least=k;opts=a;}
        }
        for(int j=0;j<12;++j)if(K[10+j]==0){
            auto a=adj[j]&choices;
            int k=__builtin_popcountll(a);
            if(!k)return;
            if(k<least){least=k;opts=a;}
        }
        for(;opts;opts&=opts-1){
            int e=__builtin_ctzll(opts);
            choices&=~(uint64_t(1)<<e);
            int i=10+u[e],j=10+v[e];
            if(!(live&covered[e]))continue;
            put(g,i,j);++K[i];++K[j];
            if(frame()){
                Bits old[6];
                assert(w-fixed<6);
                for(int h=fixed;h<w;++h){
                    old[h-fixed]=witness[h];
                    witness[h]&=~covered[e];
                }
                witness[w++]=live&covered[e];
                visit(live&~covered[e],free&~covered[e],choices&~incompatible[e]);
                --w;
                for(int h=fixed;h<w;++h)witness[h]=old[h-fixed];
            }
            --K[i];--K[j];g[i]^=bit(j);g[j]^=bit(i);
        }
    }
    void solve(){
        if constexpr(sixth){
            for(int j=0;j<4;++j)for(int i=0;i<3;++i)if(!row(j).hits[i]){
                label=10+3*j+i;
                appointed();
                break;
            }
        }else appointed();
    }
    void appointed(){
        Mask blocked=0;
        for(int j=0;j<4;++j){
            Mask a[3];
            copy_n(row(j).alive,3,a);
            if constexpr(sixth)if(base(label)==5+j)a[(label-10)%3]=0;
            blocked|=~((a[0]&a[1])|(a[1]&a[2])|(a[2]&a[0]));
        }
        // Four bases with at least two slots each can be filled.
        if(ok&~blocked)return;
        ++stat.sets;
        form();
        if(!frame())return;
        Bits live=0;
        w=c;
        for(int j=0;j<4;++j)w+=row(j).cost;
        fixed=w;
        fill_n(witness,w,Bits(0));
        for(int t=0;t<81;++t){
            if constexpr(sixth)if(use[label-10]&B(t))continue;
            Mask valid[4],all=~Mask(0);
            for(int j=0,d=t;j<4;j++,d/=3){
                valid[j]=row(j).alive[d%3];
                all&=valid[j];
            }
            if(all&ok)live|=B(t);
            for(int h=0;h<c;++h)if(all&bad[h])witness[h]|=B(t);
            int index=c;
            for(int j=0,d=t;j<4;j++,d/=3){
                int a=d%3;
                Mask avail=ok&valid[(j+1)%4]&valid[(j+2)%4]&valid[(j+3)%4];
                for(int i=0;i<3;++i){
                    Mask h=row(j).hits[i];
                    if(i==a&&avail)each(h,[&](int p){
                        Mask other=h^bit(p);
                        if(avail&chosen[p]&(other?~chosen[first(other)]:~Mask(0)))
                            witness[index]|=B(t);
                        ++index;
                    });
                    else index+=count(h);
                }
            }
            assert(index==w);
        }
        place();
        uint64_t possible=0;
        for(int i=0;i<num;++i)if((live&covered[i])&&angle(u[i],v[i]))
            possible|=uint64_t(1)<<i;
        visit(live,B(81)-1,possible);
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
    void end(Mask met,int demand){
        for(int i=0;i<demand;++i)if(!(demands[i]&~met))return;
        int f=0;
        for(int i=0;i<5;++i){
            int p=(met>>(4*i))&15;
            if(!(p&3)||!(p&12))return;
            f+=p!=15;
        }
        if(f>2)return;
        ++stat.trials;
        if(!valid_choices(4))return;
        solve();
    }
    void branch(int d,Mask met,int demand,int from,int cost,int complete){
        if(d==4){
            if(demand<10 && (demands[demand]&~met))return;
            end(met,demand);
            return;
        }
        if(demand==10){
            // Two repairs require 25 (or 27) slot contacts,
            // including at most six contacts between the four rows.
            for(int i=from;i<int(rows.size());++i){
                auto& r=rows[i];
                if(c+cost+(4-d)*r.cost+6<(sixth?27:25))break;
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
        if(count(need)>5*(4-d))return;
        for(int i=0;i<5;++i)if(count(need&(15u<<(4*i)))>4-d)return;
        size_t least=rows.size()+1;
        int which=-1;
        each(need,[&](int t){
            if(by_side[t].size()<least){least=by_side[t].size();which=t;}
        });
        for(int i:by_side[which])if(!ban[i]){
            auto& r=rows[i];
            int flag=r.complete<0?0:1<<r.complete;
            if(flag&complete)continue;
            if(d==3 && (need&~r.side))continue;
            pick[d]=i;
            if(valid_choices(d+1))
                branch(d+1,met|r.side,demand,0,cost+r.cost,complete|flag);
            ban[i]=d+1;
        }
        for(int i:by_side[which])if(ban[i]==d+1)ban[i]=0;
    }
    void run(const array<int,5>& r){
        initialise(r); generate(); init();
        stat.rows=rows.size();
        for(int i=0;i<10;++i)demands[i]=(bit(20)-1)^((i%2?10u:5u)<<(4*(i/2)));
        for(int i=0;i<int(rows.size());++i)
            each(rows[i].side,[&](int t){by_side[t].push_back(i);});
        ban.assign(rows.size(),0);
        for(int t=0;t<=10;++t)branch(0,side,t,0,0,0);
    }
};
