    // Signs of the inner products of all pairs, including common X.
    // Pair signs occupy columns 0..324, frame signs 325..333.
    // Column 334 is the constant. Negative signs are encoded by one.
    struct Parity {
        using E=unsigned long long;
        static constexpr int W=6,N=26*25/2+10;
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
        bool seen[N];
        static int idx(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
        bool add(Vec e){
            for(;;){
                int k=e.first();
                if(k<0)return true;
                if(k==N-1)return false;
                if(!seen[k]){seen[k]=true;basis[k]=e;return true;}
                e.xor_with(basis[k]);
            }
        }
        bool set(int i,int j,bool neg){
            if(i==j)return !neg;
            Vec e{};
            e.flip(idx(i,j));if(neg)e.flip(N-1);
            return add(e);
        }
        static int ori(int i){return N-10+i;}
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
        bool path(int i,int j,int c,const G& g){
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
        bool tri(int i,int j,int k,const G& g){
            return path(i,j,k,g)&&path(i,k,j,g)&&path(j,k,i,g);
        }
    };
    bool sign(){
        Parity p;
        fill_n(p.seen,p.N,false);
        for(int i=0;i<23;++i){
            if(!p.set(i,25,false))return false;
            for(int k:{0,1}){
                if(i<8){
                    if(i/2>=off(k)&&i/2<off(k)+order(k))continue;
                    if(!p.set(i,23+k,i&1))return false;
                }else{
                    int d=row((i-8)/3).code[(i-8)%3][k];
                    if(d>=0&&!p.set(i,23+k,side_of(k,d)<0))return false;
                }
            }
        }
        // The exponent order fixes the signs of all nonzero leaf
        // products. At a true zero we may use an arbitrary sign.
        for(int i=0;i<8;++i)for(int j=0;j<i;++j){
            if(i/2==j/2)continue;
            int a=(i&1)?j:i,b=(i&1)?i:j;
            int d=(j<2*STAR&&i>=2*STAR)?5:0;
            bool neg=((i^j)&1)&&rank[a/2]+d<rank[b/2];
            if(!p.set(i,j,neg))return false;
        }
        for(int i=0;i<4;++i)if(!p.orientation(i,i>=STAR))return false;
        for(int t=0;t<5;++t)for(int k:{0,1})for(int a=0;a<3;++a){
            int b=(a+1)%3,c=(a+2)%3;
            int x=row(t).code[a][k],y=row(t).code[b][k];
            if(x<0||y<0)continue;
            int z=det(2*x,2*y,order(k));
            assert(abs(z)==1);
            if(!p.projected(4+t,8+3*t+c,23+k, (k?1:-1)*side_of(k,x)*side_of(k,y)*z<0))return false;
        }
        auto next=[](int i,int step){
            if(i<8){
                int f=(step+(i%2))%3;
                return f==2?(i<2*STAR?23:24):(i&~1)+f;
            }
            return 8+3*((i-8)/3)+(i-8+step)%3;
        };
        for(int i=0;i<23;++i)for(Mask s=g[i]&(bit(i)-1);s;s&=s-1){
            int j=first(s);
            if(base(i)==base(j))continue;
            if(!p.contact(i,next(i,1),next(i,2),j,next(j,1),next(j,2),base(i),base(j)))return false;
        }
        auto distinct=[&](int i,int j){
            if(i>=23||j>=23)return i!=j;
            if(i<8&&j<8)return i!=j;
            if(i==j)return false;
            if(base(i)==base(j))return true;
            if(i<8||j<8){
                int k=min(i,j)<2*STAR?0:1;
                for(auto& d:row((max(i,j)-8)/3).code)if(d[k]>=0)return true;
            }
            return !allowed(bit(i),bit(j));
        };
        for(int i=0;i<23;++i)for(Mask s=g[i]&(bit(i)-1);s;s&=s-1){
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
        for(int i=0;i<4;++i)if(!p.tri(2*i,2*i+1,i<STAR?23:24,g))return false;
        for(int j=8;j<23;j+=3)if(!p.tri(j,j+1,j+2,g))return false;
        Mask dist[26]{};
        for(int i=0;i<26;++i)for(int j=0;j<i;++j)if(distinct(i,j)){
            dist[i]|=bit(j);dist[j]|=bit(i);
        }
        // Read off signs determined by the elimination. Within each
        // frame only propagate on rays known distinct from all axes.
        Mask pos[26]{},neg[26]{};
        for(int i=0;i<26;++i)pos[i]=bit(i);
        for(int i=p.N-2;i>=0;--i)if(p.seen[i]){
            auto& e=p.basis[i];e.flip(i);
            for(;;){
                int j=e.first();
                if(j<0||j==p.N-1||!p.seen[j])break;
                e.xor_with(p.basis[j]);
            }
            e.flip(i);
        }
        for(int j=1;j<26;++j)for(int i=0;i<j;++i)if(!(g[j]&bit(i))){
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
            for(int t=0;t<9;++t){
                int a=t<4?2*t:8+3*(t-4);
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
        for(int i=1;i<26;++i)for(Mask s=(pos[i]|neg[i])&(bit(i)-1);s;s&=s-1){
            int j=first(s);
            if(!p.set(i,j,bool(neg[i]&bit(j))))return false;
        }

        return true;
    }
