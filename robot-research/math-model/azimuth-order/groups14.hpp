// 101zo. Enumerate the side groups after fixing the graph on the
// six untouched bases. The rows and their symmetry images are from
// groups14.py. All bit sets use one bit per ray.
struct Inputs {
    enum Kind { U,P,EXTRA,EXTRA_REPEAT,EXTRA_MATE,SINGLE,REPEAT,SAME,CROSS,
                EXTRA_BOTH,EMPTY,SINGLE_EXTRA,REPEAT_EXTRA,SAME_EXTRA,
                SAME_EXTRA_BOTH,CROSS_BOTH };

    struct Group { int kind,x,y,s,r,together; };
    int p, nshape, nperm, nrow;
    vector<vector<int>> shapes, image;
    vector<Group> rows;
    vector<int> at[16];
    int degree[6]{}, repeated[6][6]{}, chosen[8], length, least[9];
    const int *type;
    Mask start[6]{};

    void run(){
        cin>>p>>nshape>>nperm>>nrow;
        assert(27<=N && N<=30 && p<=6);
        for(int i=0;i<p;i++){
            int x,y;cin>>x>>y;
            degree[x]++;degree[y]++;
            repeated[x][y]=i;
            start[x]|=bit(i);
            start[y]|=bit(i);
        }
        shapes.resize(nshape);
        for(auto& shape:shapes){
            int k;cin>>k;
            assert(k>0 && k<=8);
            shape.resize(k);
            for(auto& j:shape)cin>>j;
        }
        rows.resize(nrow);
        for(int i=0;i<nrow;i++){
            auto& g=rows[i];
            cin>>g.kind>>g.x>>g.y>>g.s>>g.r>>g.together;
            at[g.kind].push_back(i);
        }
        image.assign(nperm,vector<int>(nrow));
        for(auto& per:image)for(int& j:per)cin>>j;
        assert(cin);
        for(auto& shape:shapes){
            type=shape.data();
            length=shape.size();
            least[length]=0;
            for(int i=length-1;i>=0;i--)
                least[i]=least[i+1]+(type[i]==EXTRA||type[i]==EXTRA_REPEAT||
                    type[i]==EXTRA_MATE||type[i]==EXTRA_BOTH?1:2);
            visit(0,8,0,0);
        }
    }

    // A nonminimal prefix also rules out the full multiset. The
    // image of the whole contains the image of the prefix.
    bool canonical(int len)const{
        for(auto& per:image){
            int copy[8];
            for(int u=0;u<len;++u){
                int j=u,v=per[chosen[u]];
                while(j && copy[j-1]>v){copy[j]=copy[j-1];--j;}
                copy[j]=v;
            }
            if(lexicographical_compare(copy,copy+len,chosen,chosen+len))return false;
        }
        return true;
    }

    void visit(int i,int left,int first,Mask used){
        if(i==length){assert(!left);write();return;}
        int k=type[i];
        auto& candidates=at[k];
        for(int j=first;j<(int)candidates.size();++j){
            int index=chosen[i]=candidates[j];
            auto [kind,x,y,s,t,together]=rows[index];
            int rest=left-s-t;
            if(rest<least[i+1] || (i+1==length && rest))continue;
            int lo=i+1<length && type[i+1]==k?j:0;
            if(k==REPEAT || k==EXTRA_REPEAT || k==REPEAT_EXTRA){
                Mask m=bit(repeated[x][y]);
                if(!(m&used)&&canonical(i+1))visit(i+1,rest,lo,used|m);
                continue;
            }
            if(k==EMPTY){if(canonical(i+1))visit(i+1,rest,lo,used);continue;}
            if(degree[x]>=3 || (y>=0&&degree[y]>=3) || !canonical(i+1))continue;
            ++degree[x];if(y>=0)++degree[y];
            visit(i+1,rest,lo,used);
            --degree[x];if(y>=0)--degree[y];
        }
    }

    // Repeated anchors have indices 0 to p-1. Add the horizontal
    // labels and their anchors, then complete every remaining slot.
    void write(){
        NT=14;H=0;
        bases.assign(NT,0);
        for(int i=0;i<6;i++)bases[i]=start[i];
        fill(fixed_edges,fixed_edges+N,0);
        int next=p,j=6;
        auto label=[&](int a,int s){
            int h=next++;
            H|=bit(h);
            for(int i=a;i<a+s;i++)bases[i]|=bit(h);
            return h;
        };
        auto extra=[](int a,int b){
            fixed_edges[a]|=bit(b);fixed_edges[b]|=bit(a);
        };
        auto add=[&](int a,int b){
            bases[a]|=bit(next);bases[b]|=bit(next++);
        };
        for(int i=0;i<length;i++){
            auto [kind,x,y,s,t,together]=rows[chosen[i]];
            int h=label(j,s),g=-1;
            if(t){g=label(j+s,t);extra(h,g);}
            if(kind==U || kind==SAME){add(x,j);add(y,j+1-together);}
            else if(kind==P){add(x,j);add(y,j+s);}
            else if(kind==SINGLE)add(x,j);
            else if(kind==REPEAT)bases[j]|=bit(repeated[x][y]);
            else if(kind==EXTRA_REPEAT || kind==REPEAT_EXTRA)extra(h,repeated[x][y]);
            else if(kind!=EMPTY){
                bases[x]|=bit(next);extra(h,next++);
                if(kind==EXTRA_MATE || kind==SAME_EXTRA)add(y,j);
                if(kind==CROSS)add(y,j+s);
                if(kind==EXTRA_BOTH || kind==SAME_EXTRA_BOTH || kind==CROSS_BOTH){
                    bases[y]|=bit(next);extra(kind==CROSS_BOTH?g:h,next++);
                }
            }
            j+=s+t;
        }
        assert(j==14);
        Mask adj[30]{};
        for(auto& v:bases){
            while(popcount(v)<3)v|=bit(next++);
            assert(popcount(v)==3);
            for(Mask m=v;m;m&=m-1)adj[low(m)]|=v&~bit(low(m));
        }
        assert(next==N);
        for(int x=0;x<N;x++){
            assert(!(adj[x]&fixed_edges[x]));
            adj[x]|=fixed_edges[x];
            forbid[x]=((H&bit(x))?bit(N)-1:H)&~(adj[x]|bit(x));
            for(int y=0;y<x;y++)
                if(popcount(adj[x]&adj[y])>int(!(fixed_edges[x]&bit(y))))return;
        }

        ++records;
        State root;
        if(!read_input()||!root.init())return;
        Orders order;order.run(root);
        if(leaves)exit(2);
    }
};
