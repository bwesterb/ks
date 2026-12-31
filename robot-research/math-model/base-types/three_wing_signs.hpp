    // Adapted from four_pair_signs.hpp for seven rows and three wings.
    // Pair signs occupy columns 0..377, frame signs 378..387.
    // Column 388 is the constant. Negative signs are encoded by one.
    // This file is included inside Trial. The incremental basis is
    // rolled back after every child. At a cover recompute full signs
    // as some pairs of slots are now known to be distinct.
    struct Parity {
        using E=unsigned long long;
        static constexpr int W=7,N=28*27/2+11;
        struct Vec {
            E t[W];
            void flip(int i){t[i>>6]^=1ULL<<(i&63);}
            void xor_with(const Vec& a){for(int i=0;i<W;++i)t[i]^=a.t[i];}
            int first()const{
                for(int i=0;i<W;++i)if(t[i])return 64*i+__builtin_ctzll(t[i]);
                return -1;
            }
        };
        Vec basis[N];
        bool seen[N]{};
        int trail[N],used=0;
        void restore(int k){
            while(used>k)seen[trail[--used]]=false;
        }
        static int idx(int i,int j){if(i>j)std::swap(i,j);return j*(j-1)/2+i;}
        bool add(Vec e){
            for(;;){
                int k=e.first();
                if(k<0)return true;
                if(k==N-1)return false;
                if(!seen[k]){trail[used++]=k;seen[k]=true;basis[k]=e;return true;}
                e.xor_with(basis[k]);
            }
        }
        bool set(int i,int j,bool neg){
            if(i==j)return !neg;
            Vec e{};
            e.flip(idx(i,j));if(neg)e.flip(N-1);
            return add(e);
        }
        static int ori(int i){return N-11+i;}
        // F=(i,a,b), G=(j,c,d). Orthogonality, then the cofactor
        // equation of 056by7 section 1.
        bool contact(int i,int a,int b,int j,int c,int d,int left,int right){
            Vec t{};
            t.flip(idx(a,c));t.flip(idx(a,d));t.flip(idx(i,c));t.flip(idx(i,d));t.flip(N-1);
            if(!add(t))return false;
            Vec r{};
            r.flip(idx(b,c));r.flip(idx(b,d));r.flip(idx(i,c));r.flip(idx(i,d));r.flip(N-1);
            if(!add(r))return false;
            Vec s{};
            s.flip(idx(a,c));s.flip(idx(b,c));s.flip(idx(a,j));s.flip(idx(b,j));s.flip(N-1);
            if(!add(s))return false;
            Vec u{};
            u.flip(ori(left));u.flip(ori(right));u.flip(idx(i,c));u.flip(idx(a,j));u.flip(idx(b,d));u.flip(N-1);
            return add(u);
        }

        bool orientation(int b,bool neg){
            Vec t{};t.flip(ori(b));if(neg)t.flip(N-1);return add(t);
        }
        bool projected(int b,int u,int v,bool neg){
            Vec t{};t.flip(ori(b));t.flip(idx(u,v));if(neg)t.flip(N-1);return add(t);
        }
        // Rectangle from the three-edge paths across a contact.
        bool relation(int a,int c,int w,int v){
            Vec t{};
            if(w!=v)t.flip(idx(w,v));
            t.flip(idx(a,c));
            t.flip(idx(a,v));
            t.flip(idx(w,c));
            return add(t);
        }

        // Three-edge paths across a listed edge with third slot c.
        bool path(int i,int j,int c,const Mask* g){
            Mask left=g[i]&~(bit(j)|bit(c)),right=g[j]&~(bit(i)|bit(c));
            for(Mask a=left;a;a&=a-1)for(Mask b=right;b;b&=b-1){
                int p=::first(a),q=::first(b);
                Vec e{};
                if(p!=q)e.flip(idx(p,q));
                e.flip(idx(p,c));e.flip(idx(q,c));
                if(!add(e))return false;
            }
            return true;
        }
        bool tri(int i,int j,int k,const Mask* g){
            return path(i,j,k,g)&&path(i,k,j,g)&&path(j,k,i,g);
        }
    };
    template<class F>static void each(Mask s,F f){
        for(;s;s&=s-1)f(first(s));
    }
    Parity track;
    bool initial(Parity& p)const{
        for(int i=0;i<21;i++){
            if(!p.set(i,U,false))return false;
            for(int j=0;j<i;j++)if(positive[i]&bit(j))
                if(!p.set(i,j,false))return false;
        }
        auto dir=[](int v){return v/2+3*(1-v%2);};
        for(int v=0;v<6;v++){
            for(int w=0;w<v;w++)if(v/2!=w/2)
                if(!p.set(21+v,21+w,obtuse(dir(v),dir(w))))return false;
            int k=(9+dir(v))%12;
            Angular a{k,k};
            for(int i=0;i<21;i++){
                int s=a.side(angle[i]);
                if(s&&!p.set(i,21+v,s<0))return false;
            }
        }
        for(int i=0;i<7;i++){
            auto& w=words[shape.sig[i]];
            if(w.n&&!p.orientation(i,w.n>=2 && w.w[1]-w.w[0]>6))return false;
        }
        for(int i=7;i<10;i++)if(!p.orientation(i,true))return false;
        auto next=[](int i,int step){
            if(i<21)return i/3*3+(i+step)%3;
            int a=(i-21)%2;
            int f=(step+a)%3;
            return f==2?U:i-a+f;
        };
        auto base=[](int i){return i<21?i/3:7+(i-21)/2;};
        auto distinct=[&](int i,int j){
            if(i>=21||j>=21)return i!=j;
            if(i==j)return false;
            return !(same[i]&bit(j))||(related[i/3]&bit(j));
        };
        for(int i=0;i<27;++i)for(Mask s=g[i]&(bit(i)-1);s;s&=s-1){
            int j=first(s);
            if(base(i)==base(j))continue;
            if(!p.contact(i,next(i,1),next(i,2),j,next(j,1),next(j,2),base(i),base(j)))return false;
        }
        for(int i=0;i<27;++i)for(Mask s=g[i]&(bit(i)-1);s;s&=s-1){

            int j=first(s);
            if(base(i)==base(j))continue;
            int a=next(i,1),c=next(j,1);
            for(Mask l=g[i]&~(bit(j)|bit(a));l;l&=l-1){
                int w=first(l);
                if(!distinct(w,j))continue;
                for(Mask r=g[j]&~(bit(i)|bit(c));r;r&=r-1){
                    int v=first(r);
                    if(!distinct(v,i))continue;
                    if(!p.relation(a,c,w,v))return false;
                }
            }
        }
        for(int i=21;i<27;i+=2)if(!p.tri(i,i+1,U,g))return false;
        for(int j=0;j<21;j+=3)if(!p.tri(j,j+1,j+2,g))return false;
        return true;
    }
    bool distinct(int i,int j)const{
        if(i>=21||j>=21)return i!=j;
        if(i==j)return false;
        return !(same[i]&bit(j))||(related[i/3]&bit(j));
    }
    static int next(int i,int step){
        if(i<21)return i/3*3+(i+step)%3;
        assert(i<27);
        int a=(i-21)%2;
        int f=(step+a)%3;
        return f==2?U:i-a+f;
    }
    bool add_path(int i,int j){
        auto& p=track;
        int a=next(i,1),b=next(i,2);
        // Add j on the left of the three-edge paths across the two
        // basis edges at i.
        for(int k=0;k<2;k++){
            for(Mask r=g[a]&~(bit(i)|bit(b));r;r&=r-1){
                int y=first(r);
                Parity::Vec line{};
                if(y!=j)line.flip(p.idx(j,y));
                line.flip(p.idx(j,b));line.flip(p.idx(y,b));
                if(!p.add(line))return false;
            }
            std::swap(a,b);
        }
        // Add j on the left of paths across a previously present contact.
        for(Mask s=g[i]&~(bit(a)|bit(b)|bit(j));s;s&=s-1){
            int k=first(s);
            if(!distinct(j,k))continue;
            int c=next(k,1);
            for(Mask r=g[k]&~(bit(i)|bit(c));r;r&=r-1){
                int v=first(r);
                if(distinct(v,i)&&!p.relation(a,c,j,v))return false;
            }
        }
        return true;
    }
    bool append(int i,int j){
        auto& p=track;
        int a=next(i,1),c=next(j,1);
        if(!p.contact(i,a,next(i,2),j,c,next(j,2),i/3,j/3))return false;
        if(!add_path(i,j)||!add_path(j,i))return false;
        for(Mask l=g[i]&~(bit(j)|bit(a));l;l&=l-1){
            int w=first(l);
            if(!distinct(w,j))continue;
            for(Mask r=g[j]&~(bit(i)|bit(c));r;r&=r-1){
                int v=first(r);
                if(distinct(v,i)&&!p.relation(a,c,w,v))return false;
            }
        }
        return true;
    }
    bool sign()const{
        Parity p;
        if(!initial(p))return false;
        Mask dist[28]{};
        for(int i=0;i<28;++i)for(int j=0;j<i;++j)if(distinct(i,j)){
            dist[i]|=bit(j);dist[j]|=bit(i);
        }
        // Read off signs determined by the elimination. Within each
        // frame only propagate on rays known distinct from all axes.
        Mask pos[28]{},neg[28]{};
        for(int i=0;i<28;++i)pos[i]=bit(i);
        for(int i=p.N-2;i>=0;--i)if(p.seen[i]){
            auto& e=p.basis[i];e.flip(i);
            for(;;){
                int j=e.first();
                if(j<0||j==p.N-1||!p.seen[j])break;
                e.xor_with(p.basis[j]);
            }
            e.flip(i);
        }
        for(int j=1;j<28;++j)for(int i=0;i<j;++i)if(!(g[j]&bit(i))){
            int d=p.idx(i,j);
            if(!p.seen[d])continue;
            auto& e=p.basis[d];e.flip(d);
            int k=e.first();
            if(k<0||k==p.N-1){
                auto q=k<0?pos:neg;q[i]|=bit(j);q[j]|=bit(i);
            }
            e.flip(d);
        }
        int steps=0;
        bool again=true;
        while(again&&++steps<=8){
            again=false;
            for(int t=0;t<10;++t){
                int a=t<7?3*t:21+2*(t-7);
                int b=next(a,1),c=next(a,2);
                Mask separate=dist[a]&dist[b]&dist[c];
                for(Mask l=separate;l;l&=l-1){
                    int i=first(l);
                    Mask yes=l&~bit(i),no=yes;
                    for(int d:{a,b,c}){
                        if(g[d]&bit(i))continue;
                        if(pos[d]&bit(i)){
                            yes &= pos[d]|g[d];
                            no &= neg[d]|g[d];
                        }else if(neg[d]&bit(i)){
                            yes &= neg[d]|g[d];
                            no &= pos[d]|g[d];
                        }else{
                            yes &= g[d];no &= g[d];
                        }
                    }
                    if(yes&(g[i]|neg[i]|no))return false;
                    if(no&(g[i]|pos[i]))return false;
                    yes&=~pos[i];no&=~neg[i];
                    if(yes||no){
                        again=true;
                        each(yes,[&](int j){pos[j]|=bit(i);});
                        each(no,[&](int j){neg[j]|=bit(i);});
                        pos[i]|=yes;neg[i]|=no;
                    }
                }
            }
        }
        for(int i=1;i<28;++i)for(Mask s=(pos[i]|neg[i])&(bit(i)-1);s;s&=s-1){
            int j=first(s);
            if(!p.set(i,j,bool(neg[i]&bit(j))))return false;
        }

        return true;
    }
