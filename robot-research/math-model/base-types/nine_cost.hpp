// Included inside Cover of 028b. See nine_cost.py for the insertion sites.
#ifdef KS_THREE_NORMALS
    static constexpr int labels=3;
#else
    static constexpr int labels=2;
#endif
    Graph bare{};
    Set incident[19], destination[19][labels], invalidate[edge_limit];
    int group[19]{}, r[19]{}, minD[19]{}, pairD[19]{}, budget=36;
    Mask mandatory=0;

    void initialise() {
        bare=g;
        for (size_t i=0; i<edge.size(); ++i) {
            incident[edge[i].first].set(i);
            incident[edge[i].second].set(i);
        }
        for (Mask t : contexts)
            for (Mask s=t; s; s&=s-1) ++r[first(s)];
        for (int i=0; i<n; ++i) {
            budget-=r[i]*(r[i]-1)/2;
            for (Mask s=g[i]&(bit(i)-1); s; s&=s-1) {
                int j=first(s);
                if (r[i]>1 && r[j]>1) budget-=(r[i]-1)*(r[j]-1)-1;
            }
            // Directed contacts already present outside each occurrence.
            int common=0;
            for (Mask s=g[i]; s; s&=s-1) common+=r[first(s)]>1;
            minD[i]=common;
            for (Mask t : contexts) if (t&bit(i)) {
                int d=common;
                for (Mask s=t^bit(i); s; s&=s-1) d-=r[first(s)]>1;
                minD[i]=std::min(minD[i],d);
                if (size_of(t)==2) pairD[i]=d;
            }
            if (!minD[i]) mandatory|=bit(i);
        }
    }

    void grouped_visit(const Set& all,int shared) {
        // Each vertex has at most one neighbour in each group.
        for (int i=0; i<n; ++i)
            for (auto& x : destination[i]) x.reset();
        for (size_t j=0; j<edge.size(); ++j) {
            auto [x,y]=edge[j];
            if (y<2*k) destination[x][group[y]].set(j);
            if (x<2*k) destination[y][group[x]].set(j);
        }
        Set initial=all;
        for (int i=0; i<2*k; ++i)
            for (Mask s=g[i]; s; s&=s-1)
                initial&=~destination[first(s)][group[i]];
        for (size_t j=0; j<edge.size(); ++j) {
            auto [x,y]=edge[j];
            invalidate[j].reset();
            if (y<2*k) invalidate[j]|=destination[x][group[y]];
            if (x<2*k) invalidate[j]|=destination[y][group[x]];
        }
        budget-=shared;
        visit(initial,Set{});
        budget+=shared;
    }

#ifdef KS_THREE_NORMALS
    void partitions(const Set& all,const Groups& p,int i,int count,
                    int* sizes,int* required,Mask* used,int shared) {
        if (count+k-i<3) return;
        if (i==k) {
            grouped_visit(all,shared);
            return;
        }
        // Open groups in order of first appearance.
        for (int j=0; j<3 && j<=count; ++j) {
            if (sizes[j]==3 || required[j]+p.degree[i]>n ||
                (used[j]&p.adjacent[i])) continue;
            group[2*i]=group[2*i+1]=j;
            ++sizes[j];
            required[j]+=p.degree[i];
            used[j]|=p.adjacent[i];
            partitions(all,p,i+1,std::max(j+1,count),sizes,required,used,
                       shared+sizes[j]-1);
            used[j]^=p.adjacent[i];
            required[j]-=p.degree[i];
            --sizes[j];
        }
    }

    void assign_groups(const Set& all) {
        int sizes[3]{}, required[3]{};
        Mask used[3]{};
        partitions(all,Groups(g,k),0,0,sizes,required,used,0);
    }
#else
    void assign_groups(const Set& all) {
        Groups p(g,k);
        for (Mask side=1; side<bit(k-1); ++side) if (p.possible(side,n)) {
            int l=size_of(side), h=k-l;
            if (l>3 || h>3) continue;
            for (int i=0; i<2*k; ++i) group[i]=(side>>(i/2))&1;
            grouped_visit(all,(l*(l-1)+h*(h-1))/2);
        }
    }
#endif

    bool limits(Set& free,Set& options,size_t& least) const {
        int upper=budget;
        for (int i=0; i<n; ++i) if (r[i]>1) {
            Mask s=g[i]&~bare[i];
            upper-=(r[i]-1)*std::max(size_of(s),int(minD[i]==0));
            for (Mask z=s&(bit(i)-1); z; z&=z-1)
                upper-=(r[i]-1)*(r[first(z)]-1);
        }
        // 056ae. f bounds the number of low pairs in any completion.
        constexpr int f2[]={0,0,30,29,27,25,23}, f1[]={0,0,19,17,15,13,11};
        int f=upper>=f2[k]?2:upper>=f1[k]?1:0;
        Mask low=0, need=0;
        for (Mask m=mandatory; m; m&=m-1) {
            int i=first(m);
            if (g[i]==bare[i]) need|=bit(i);
        }
        int occupied[labels]={}, p[12]{};
        for (int i=0; i<2*k; ++i) {
            p[i]=pairD[i]+size_of(g[i]&~bare[i]);
            if (p[i]<2 && p[i]+int((free&incident[i]).count())<2)
                low|=bit(i/2);
        }
        if (size_of(low)>f) return false;
        // Reserve future neighbours at all other pair endpoints if tight.
        for (int i=0; i<2*k; ++i) {
            int extra=!!(need&bit(i));
            if (size_of(low)==f && !(low&bit(i/2))) {
                extra=std::max(extra,2-p[i]);
                if (extra) need|=bit(i);
            }
            occupied[group[i]]+=size_of(g[i])+extra;
        }
        int largest=*std::max_element(occupied,occupied+labels);
        if (largest>n) return false;
        if (largest==n)
            for (int i=0; i<2*k; ++i)
                if (occupied[group[i]]==n && !(need&bit(i))) free&=~incident[i];
        // Add mandatory incidences to the choice of a shortest row.
        for (Mask m=need; m; m&=m-1) {
            Set a=incident[first(m)]&free;
            if (a.none()) return false;
            if (a.count()<least) {
                options=a;
                least=a.count();
            }
        }
        return true;
    }

    bool nine_survivor() const {
        static cosine::Test test;
        static support::Test st;
        static TrialKey keys;
        cosine::Mask q[cosine::Max] = {};
        std::copy_n(g.begin(),n,q);
        for (int i=0; i<2*k; ++i) {
            int x=n+group[i];
            q[i]|=bit(x);
            q[x]|=bit(i);
        }
        int pole=n+labels;
        q[pole]=bit(pole); // mark the pole in the key
        for (int j=n; j<pole; ++j) {
            q[j]|=bit(pole);
            q[pole]|=bit(j);
        }
        if (!keys.fresh(q,pole+1)) return false;
        q[pole]^=bit(pole);
        ++unique_trials;
        return !test.refuted(pole+1,q,1) && !st.refuted(pole+1,q,12);
    }
