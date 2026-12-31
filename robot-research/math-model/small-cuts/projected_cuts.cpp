// 057zzbl. On either five marks with a basis, or six with two
// intersecting bases, agreement on four determines all marked bits.
// Reuse the path signs of 054d. The unused renamed entry point
// can give an implicit-return warning.
#define main unused_separation_main
#include "three_separation.cpp"
#undef main
#include <fstream>
#include <unordered_map>

namespace {
int first(Mask x) { return countr_zero(x); }

using Graph=array<Mask,18>;
struct Record {
    Mask marks;
    int type,legal;
};
struct Side {
    int size=0,type=0,edges=0,witnesses=0;
    Graph adj{};
};

template<int m> struct Check {
    // At m=5 labels are i,j,k,x,y with basis i,j,k.
    // At m=6 labels are u,a,b,c,d,x with bases u,a,b and u,c,d.
    static constexpr int edge_count=m*(m-1)/2;
    static constexpr int states=m==5 ? 12 : 10;
    static constexpr int allowed=(1<<states)-1;
    int within[1<<m]{};
    int relabel[12][1<<m]{},pairs[12][1<<edge_count]{},types[12][1<<states]{};
    int state[1<<m],num=0;
    int markid[1<<18]{};
    vector<Side> anchors;
    struct Group { int witnesses; vector<int> rows; };
    unordered_map<int,vector<Group>> groups;
    uint64_t saved[19][2]{},compared[19][2]{},attempts[19][2]{},
             joined[19][2]{},passed[19][2]{};

    void prepare() {
        fill_n(state,1<<m,-1);
        int words[states],count=0;
        if constexpr (m==5) {
            for (int i=0; i<3; i++) for (int v=0; v<4; v++)
                words[count++]=bit(i)|(v<<3);
        } else {
            for (int x=0; x<2; x++) words[count++]=1|(x<<5);
            for (int i:{1,2}) for (int j:{3,4}) for (int x=0; x<2; x++)
                words[count++]=bit(i)|bit(j)|(x<<5);
        }
        assert(count==states);
        for (int j=0; j<states; j++) state[words[j]]=j;
        int pair[edge_count],k=0;
        for (int i=1; i<m; i++) for (int j=0; j<i; j++) pair[k++]=bit(i)|bit(j);
        for (int i=0; i<(1<<m); i++) for (int j=0; j<edge_count; j++)
            if (!(pair[j]&~i)) within[i]|=bit(j);

        array<int,m> order;
        for (int i=0; i<m; i++) order[i]=i;
        do {
            if constexpr (m==5) {
                if (order[3]<3 || order[4]<3) continue;
            } else {
                if (order[0]!=0 || order[5]!=5) continue;
                if ((order[1]<=2)!=(order[2]<=2)) continue;
            }
            int p=num++;
            for (int v=1; v<1<<m; v++)
                relabel[p][v]=relabel[p][v&(v-1)]|bit(order[first(v)]);
            for (int v=1; v<1<<edge_count; v++)
                pairs[p][v]=pairs[p][v&(v-1)]|within[relabel[p][pair[first(v)]]];
            for (int v=1; v<1<<states; v++) {
                int w=state[relabel[p][words[first(v)]]];
                assert(w>=0);
                types[p][v]=types[p][v&(v-1)]|bit(w);
            }
        } while (next_permutation(order.begin(),order.end()));
        assert(num==(m==5 ? 12 : 8));
    }

    void store(const Side& x) {
        ++saved[x.size][0];
        int id=anchors.size();
        anchors.push_back(x);
        for (int j=0; j<num; j++) {
            int e=pairs[j][x.edges], t=types[j][x.type], h=pairs[j][x.witnesses];
            auto& v=groups[(e<<states)+t];
            auto it=find_if(v.begin(),v.end(),[&](const Group& q){
                return q.witnesses==h;
            });
            if (it==v.end()) {
                v.push_back({h,{}});
                it=v.end()-1;
            }
            it->rows.push_back(id*num+j);
        }
    }

    void attach(const Side& t,int perm,int start) {
        int idx[18];
        for (int i=0; i<m; i++) idx[i]=first(relabel[perm][1<<i]);
        for (int i=m; i<t.size; i++) idx[i]=start++;
        for (int i=0; i<t.size; i++) for (Mask v=t.adj[i]; v; v&=v-1)
            g[idx[i]]|=bit(idx[first(v)]);
    }

    void test(const Side& x,int perm,const Side& y,int miss) {
        ++attempts[y.size][miss];
        n=x.size+y.size-m;
        assert(n<=31);
        fill_n(g,n,0);
        attach(x,perm,m);
        attach(y,0,x.size);
        // With five marks and one uncovered, x,y could be adjacent
        // in the true graph but cannot have a common neighbour as well.
        if (m==5 && miss && (g[3]&bit(4)) && (y.adj[3]&y.adj[4])) return;
        for (int i=0; i<n; i++) {
            if (popcount(g[i])<3) return;
            for (int j=0; j<i; j++) if (popcount(g[i]&g[j])>1) return;
        }
        ++joined[y.size][miss];
        if (!paths<31>()) return;
        ++passed[y.size][miss];
        for (int i=0; i<n; i++) cout<<g[i]<<" ";
        cout<<"\n";
    }

    void compare(const Side& y,int miss) {
        ++compared[y.size][miss];
        for (int s=0; s<=(m==5 ? miss : 0); ++s) {
            int e=y.edges|(s<<9); // pair x,y is index 9 with five marks
            int usable=allowed^y.type;
            for (int t=usable; t; t=(t-1)&usable) {
                auto it=groups.find((e<<states)+t);
                if (it==groups.end()) continue;
                for (auto& q:it->second) if (!(q.witnesses&y.witnesses))
                    for (int z:q.rows) test(anchors[z/num],z%num,y,miss);
            }
        }
    }

    // The projected coordinates are 0,1,3,4 with five marks,
    // and 0,1,3,5 with six. Reconstruct the omitted basis members.
    void consider(const Graph& graph,int len,Record r,array<int,m> labels,
                  bool first_pass,int miss) {
        Mask u=0;
        int idx[18];
        for (int j=0; j<m; j++) {
            u|=bit(labels[j]);
            idx[labels[j]]=j;
        }
        assert(popcount(u)==m && !(r.marks&~u));
        for (Mask p=u; p; p&=p-1)
            if ((m==5 || first(p)!=labels[0]) && !(graph[first(p)]&~u)) return;
        int k=m;
        for (int j=0; j<len; j++) if (!(u&bit(j))) idx[j]=k++;
        Side y;
        y.size=len;
        for (int i=0; i<len; i++) for (Mask d=graph[i]; d; d&=d-1)
            y.adj[idx[i]]|=bit(idx[first(d)]);
        for (int i=0; i<m; i++) for (Mask p=y.adj[i]&((1<<m)-1); p; p&=p-1)
            y.edges|=within[bit(i)|bit(first(p))];
        for (int i=m; i<len; i++) y.witnesses|=within[y.adj[i]&((1<<m)-1)];
        for (int t=r.type; t; t&=t-1) {
            int w=first(t),z=0;
            for (Mask q=r.marks; q; q&=q-1,w>>=1)
                if (w&1) z|=bit(idx[first(q)]);
            if (!(z&3)) z|=bit(2);
            if (m==6 && !(z&9)) z|=bit(4);
            assert(state[z]>=0);
            y.type|=bit(state[z]);
        }
        if (!first_pass) compare(y,miss);
        else if (m==5 ? popcount(unsigned(y.type&0x111))==1 : (y.type&3)==2)
            store(y);
    }

    void enumerate(const Graph& graph,int len,Record r,bool first_pass,int miss) {
        Mask R=r.marks;
        Mask q=miss ? R^bit(len-1) : R;
        if constexpr (m==5) {
            for (Mask a=q; a; a&=a-1)
                for (Mask b=(a&(a-1))&graph[first(a)]; b; b&=b-1) {
                    int i=first(a),j=first(b);
                    Mask z=graph[i]&graph[j];
                    if (!z || (z&R)) continue;
                    int k=first(z);
                    if (!miss && (k>i || !markid[(R^bit(i))|z] ||
                                  !markid[(R^bit(j))|z])) continue;
                    Mask v=R^bit(i)^bit(j);
                    consider(graph,len,r,{i,j,k,first(v),first(v&(v-1))},first_pass,miss);
                }
        } else {
            for (Mask s=q; s; s&=s-1) {
                int u=first(s);
                for (Mask i=q&graph[u]; i; i&=i-1)
                    for (Mask j=i&(i-1); j; j&=j-1) {
                        int a=first(i),c=first(j);
                        Mask v=graph[u]&graph[a],w=graph[u]&graph[c];
                        if (!v || !w || (v&w) || ((v|w)&R)) continue;
                        int b=first(v),d=first(w);
                        if (!miss && (b>a || d>c || !markid[(R^bit(a))|v] ||
                            !markid[(R^bit(c))|w] ||
                            !markid[(R^bit(a)^bit(c))|v|w])) continue;
                        int x=first(R^bit(u)^bit(a)^bit(c));
                        consider(graph,len,r,{u,a,b,c,d,x},first_pass,miss);
                    }
            }
        }
    }

    void read(const char* file,bool first_pass,int miss) {
        ifstream in(file);
        assert(in);
        vector<Record> records;
        Graph graph{};
        int len,count;
        while (in>>len>>count) {
            assert(len>=5 && len<=18 && count>0);
            records.resize(count);
            for (int i=0; i<len; i++) in>>graph[i];
            for (auto& r:records) {
                in>>r.marks>>r.type>>r.legal;
                assert(in && popcount(r.marks)==4 && !(r.marks>>len));
                assert(!miss || (r.marks&bit(len-1)));
                markid[r.marks]=r.type;
            }
            if (miss || count>=(m==5 ? 3 : 4))
                for (auto r:records) enumerate(graph,len,r,first_pass,miss);
            for (auto r:records) markid[r.marks]=0;
        }
        assert(in.eof());
    }

    void run(const char* covered,const char* uncovered) {
        prepare();
        read(covered,true,0);
        cerr<<m<<" anchors "<<anchors.size()<<"\n";
        read(covered,false,0);
        read(uncovered,false,1);
        for (int i=0; i<=18; ++i) for (int j=0; j<2; ++j) if (compared[i][j])
            cerr<<m<<" "<<i<<" "<<j<<" "<<saved[i][j]<<" "<<compared[i][j]<<" "
                <<attempts[i][j]<<" "<<joined[i][j]<<" "<<passed[i][j]<<"\n";
    }
};
Check<5> five;
Check<6> six;
} // namespace

int main(int argc,char** argv) {
    assert(argc==3);
    five.run(argv[1],argv[2]);
    six.run(argv[1],argv[2]);
}
