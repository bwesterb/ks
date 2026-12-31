// 056bd. Crossing obstructions between five and four active bases.
#include "active_parts.hpp"
#include "active_support.hpp"
#include <cstdlib>

using namespace std;
using Line = uint64_t;

struct Summary {
    long long roots=0, nodes=0, minimal=0, terminal=0;
} summary;

support::Test supports;
cosine::Test tester;

struct Right {
    Half& h;
    Option& x;
    Line miss[4096]{},flags[12]{};
    int cost[4096]{};

    Right(Half& h,Option& x) : h(h), x(x) {
        // miss[s] records the right choices avoiding the slots of s.
        assert(h.size<=12 && x.sets.size()<=63);
        miss[0]=(Line(1)<<x.sets.size())-1;
        for(int i=0;i<int(x.sets.size());i++)
            for(Mask v=x.sets[i];v;v&=v-1) flags[first(v)]|=Line(1)<<i;
        for(Mask s=1;s<=h.all;s++) miss[s]=miss[s&(s-1)]&~flags[first(s)];

        // Minimum additional weight to hit all right choices.
        for(int s=h.all;s>=0;s--) {
            if(!miss[s]) continue;
            int k=99;
            for(Mask v=x.sets[__builtin_ctzll(miss[s])];v;v&=v-1)
                k=min(k,1+(first(v)<h.shared)+cost[s|(v&-v)]);
            cost[s]=k;
        }
    }
};

struct Search {
    Half& a;
    Half& b;
    Option& A;
    Option& B;
    Right& R;
    int offset,pole,rr[24],k[24],limit[24],partner[24]{};
    Mask active,required,ord,dead;
    Mask g[24]{},extra[24]{},ban[13]{},out[13]{},rev[12]{};
    Pattern onside[13]{},allA=0;
    bool valid=true;

    Search(Half& a,Option& A,Right& R) : a(a), b(R.h), A(A), B(R.x), R(R) {
        offset=a.size;
        pole=offset+b.size;
        ord=a.ordinary|(b.ordinary<<offset);
        dead=A.dead|(B.dead<<offset);
        active=(bit(pole)-1)^dead;
        required=active&(a.required|(b.required<<offset));
        assert(a.size<=13 && pole<=23 && A.sets.size()<=127);
        for(int i=0;i<offset;i++) {
            extra[i]=A.extra[i];
            g[i]=extra[i]|a.mates[i];
        }
        for(int i=0;i<b.size;i++) {
            extra[i+offset]=B.extra[i]<<offset;
            g[i+offset]=(B.extra[i]|b.mates[i])<<offset;
        }
        g[pole]=dead;
        for(Mask r=dead;r;r&=r-1) g[first(r)]|=bit(pole);
        for(int i=0;i<pole;i++) {
            rr[i]=1+!!(ord&bit(i));
            k[i]=size_of(g[i]&ord)+size_of(extra[i]);
            limit[i]=5-rr[i]+!!(g[i]&dead);
            if(g[i]&dead) {
                int z=first(g[i]&dead);
                Mask pair=g[z]&active;
                assert(size_of(pair)==2 && (pair&bit(i)));
                partner[i]=first(pair^bit(i))+1;
            }
        }
        if(size_of(dead)==4) {
            // 056bf. One of the four inactive slots is an ordinary mate of X.
            int q1=0,q2=0;
            for(Mask r=dead;r;r&=r-1) {
                int d=size_of(g[first(r)]&ord);
                if(d==1) q1++;
                if(d==2) q2++;
            }
            if(q1+2*q2<2 || q2>1 || q1+q2>2) {
                valid=false;
                return;
            }
            for(Mask r=ord;r;r&=r-1)
                if(!partner[first(r)]) limit[first(r)]=2;
            // A pair carrying two ordinary rays determines the ordinary mate.
            if(q2) for(Mask r=dead;r;r&=r-1) {
                Mask pair=g[first(r)]&active;
                if(size_of(pair&ord)==1)
                    for(Mask v=pair;v;v&=v-1) limit[first(v)]--;
            }
        }
        for(Mask r=active;r;r&=r-1) if(!legal(first(r))) valid=false;
        for(int i=0;i<int(A.sets.size());i++)
            for(Mask t=A.sets[i];t;t&=t-1) onside[first(t)]|=Pattern(1)<<i;
        allA=(Pattern(1)<<A.sets.size())-1;
    }

    bool legal(int i) const {
        if(k[i]>limit[i]) return false;
        if(partner[i]) {
            int w=partner[i]-1;
            if(k[i]+rr[i]==6 && k[w]>rr[i]+1) return false;
            if(k[w]+rr[w]==6 && k[i]>rr[w]+1) return false;
        }
        return true;
    }

    // Witnesses for deleting a single edge internal to either half.
    bool possible_relax() const {
        for(auto& row:A.relax) {
            bool ok=false;
            for(Mask s:row) {
                Mask blocked=0;
                for(Mask r=s;r;r&=r-1) blocked|=out[first(r)];
                if(R.miss[blocked]) {
                    ok=true;
                    break;
                }
            }
            if(!ok) return false;
        }
        for(auto& row:B.relax) {
            bool ok=false;
            for(Mask s:row) {
                Mask blocked=0;
                for(Mask r=s;r;r&=r-1) blocked|=rev[first(r)];
                auto rem=allA;
                for(Mask r=blocked;r;r&=r-1) rem&=~onside[first(r)];
                if(rem) {
                    ok=true;
                    break;
                }
            }
            if(!ok) return false;
        }
        return true;
    }

    bool minimal() const {
        if(!possible_relax()) return false;
        for(int i=0;i<offset;i++) for(Mask z=out[i];z;z&=z-1) {
            auto need=z&-z;
            bool ok=false;
            for(Mask s:A.sets) if(s&bit(i)) {
                Mask covered=out[i]^need;
                for(Mask r=s^bit(i);r;r&=r-1) covered|=out[first(r)];
                if(R.miss[covered]) {
                    ok=true;
                    break;
                }
            }
            if(!ok) return false;
        }
        return true;
    }

    bool least() const {
        for(auto& m:B.autos) for(auto& n:A.autos) {
            for(int j=0;j<b.size;j++) {
                Mask x=n.image(rev[m.pos[j]]);
                if(x<rev[j]) return false;
                if(x>rev[j]) break;
            }
        }
        return true;
    }

    void test() {
        if(!minimal()) return;
        if(size_of(dead)==4) {
            int high=0;
            for(Mask r=dead;r;r&=r-1) {
                Mask pair=g[first(r)]&active;
                if(size_of(pair&ord)==1) {
                    int i=first(pair),j=first(pair^bit(i));
                    if(k[i]+rr[i]==6 || k[j]+rr[j]==6) high++;
                }
            }
            if(high>1) return;
        }
        summary.minimal++;
        if(!least()) return;
        summary.terminal++;
        if(supports.refuted(pole+1,g,64) || tester.refuted(pole+1,g,64)) return;
        for(int i=0;i<=pole;i++) cerr<<g[i]<<" ";
        cerr<<endl;
        assert(false && "Unresolved graph");
    }

    void add(int i,int j) {
        out[i]|=bit(j);
        rev[j]|=bit(i);
        j+=offset;
        g[i]|=bit(j);
        extra[i]|=bit(j);
        g[j]|=bit(i);
        extra[j]|=bit(i);
        k[i]+=rr[j];
        k[j]+=rr[i];
    }

    void remove(int i,int j) {
        out[i]^=bit(j);
        rev[j]^=bit(i);
        j+=offset;
        g[i]^=bit(j);
        extra[i]^=bit(j);
        g[j]^=bit(i);
        extra[j]^=bit(i);
        k[i]-=rr[j];
        k[j]-=rr[i];
    }

    Mask bad(int i) const {
        Mask near=g[i];
        for(Mask r=g[i];r;r&=r-1) {
            int j=first(r);
            near|=g[j];
            for(Mask q=g[j];q;q&=q-1) near|=g[first(q)];
        }
        return near>>offset;
    }

    void solve() {
        summary.nodes++;
        int cap[24];
        Mask need=0,free=0;
        Mask possible[3][7]{};
        // cap[i] bounds the further increase in k[i].
        for(Mask r=active;r;r&=r-1) {
            int i=first(r);
            if(!extra[i]) need|=bit(i);
            int c=limit[i]-k[i];
            for(Mask u=extra[i];u && c>0;u&=u-1)
                c=min(c,8-k[i]-k[first(u)]);
            cap[i]=c;
            if(c<=0) continue;
            free|=bit(i);
            if(i>=offset) {
                possible[1][k[i]+rr[i]]|=bit(i-offset);
                if(c>=2) possible[2][k[i]+rr[i]]|=bit(i-offset);
            }
        }
        need&=required;
        if(need&~free) return;
        // possible[u][v] permits an incoming weight u and requires r+k<=v.
        for(int j=1;j<=6;j++)
            for(int u=1;u<=2;u++) possible[u][j]|=possible[u][j-1];
        Mask allow[13]{},wanted=need>>offset;
        for(Mask r=free&a.all;r;r&=r-1) {
            int i=first(r);
            Mask targets=possible[rr[i]][min(6,8-k[i]-rr[i])]&~ban[i];
            if(cap[i]<2) targets&=~b.ordinary;
            if(targets) targets&=~bad(i);
            if(!targets && (need&bit(i))) return;
            allow[i]=targets;
            wanted&=~targets;
        }
        if(wanted) return;

        Mask bestS=0,bestL=0;
        int best=100;
        for(Mask s:A.sets) {
            Mask seen=0,total=0;
            int spare=0;
            for(Mask r=s;r;r&=r-1) {
                int i=first(r);
                seen|=out[i];
                total|=allow[i];
                spare+=cap[i];
            }
            auto remaining=R.miss[seen];
            if(!remaining) continue;
            if(R.miss[total|seen] || R.cost[seen]>spare) return;
            for(Line seq=remaining;seq;seq&=seq-1) {
                Mask l=B.sets[__builtin_ctzll(seq)];
                int h=0;
                for(Mask r=s;r;r&=r-1) h+=size_of(l&allow[first(r)]);
                if(h<best) {
                    best=h;
                    bestS=s;
                    bestL=l;
                }
                if(h==1) break;
            }
            if(best==1) break;
        }
        if(!bestS) {
            if(!need) test();
            return;
        }
        // Branch on the first new crossing between the two chosen sets.
        for(Mask r=bestS;r;r&=r-1) {
            int i=first(r);
            for(Mask jv=allow[i]&bestL;jv;jv&=jv-1) {
                int j=first(jv);
                add(i,j);
                if(legal(i) && legal(j+offset)) solve();
                remove(i,j);
                ban[i]|=bit(j);
            }
        }
        for(Mask r=bestS;r;r&=r-1) ban[first(r)]^=allow[first(r)]&bestL;
    }
};

int main(int argc,char** argv) {
#ifdef NDEBUG
    return 2;
#endif
    if(argc!=4) return 2;
    Half h[11];
    int left=atoi(argv[1]),right=atoi(argv[2]),d=atoi(argv[3]);
    assert(left>=0 && left<7 && right>=7 && right<=10 && d>=2 && d<=4);
    assert(right<10 || (d==4 && (left==3 || left==4)));
    for(int i=0;i<=right;i++) {
        h[i].read(cin);
        assert(h[i].index==i);
    }
    auto& a=h[left];
    auto& b=h[right];
    Generate(a,d==4).all();
    Generate(b,d==4).all();
    for(int p=0;p<=d;p++) {
        for(auto& y:b.options[d-p]) {
            Right R(b,y);
            for(auto& x:a.options[p]) {
                ++summary.roots;
                Search q(a,x,R);
                if(q.valid) q.solve();
            }
        }
    }
    cout<<left<<" "<<right<<" "<<d<<" "<<summary.roots<<" "<<summary.nodes
        <<" "<<summary.minimal<<" "<<summary.terminal<<endl;
}
