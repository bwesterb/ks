    vector<int> live_rows[38], incidence[edge_limit];
    int selected[37]{}, witness[edge_limit]{};

    void index_rows() {
        for(int r=0; r<int(rows.size()); ++r){
            live_rows[0].push_back(r);
            for(size_t e=0; e<edge.size(); ++e)
                if(rows[r][e]) incidence[e].push_back(r);
        }
    }

    // Ordered involutions. The first currently chosen edge on the
    // disfavoured side needs an earlier win or a tie.
    bool lex_rows(const Set& free,const Set& chosen,Set& options,size_t& least)const {
        for(const auto& moved:permutations){
            Set buy;
            for(auto [i,j]:moved) if(i<j){
                if(chosen[i]){
                    if(!chosen[j])break;
                    continue;
                }
                if(free[i])buy.set(i);
                if(chosen[j]){
                    if(buy.none())return false;
                    if(buy.count()<least){least=buy.count();options=buy;}
                    break;
                }
            }
        }
        return true;
    }

    // Keep indices of unhit transversals, and cache one private
    // transversal per chosen edge. Recheck each witness before use.
    bool unmet(const Set& free,const Set& chosen,Set& options,size_t& least,
               int depth,int last){
        assert(depth<=36);
        auto& next=live_rows[depth+1];
        next.clear();
        bool hit=depth==0;
        for(int r:live_rows[depth]){
            const auto& row=rows[r];
            if(depth && row[last]){hit=true;witness[last]=r;continue;}
            Set avail=row&free;
            if(avail.none())return false;
            if(least>1 && avail.count()<least){least=avail.count();options=avail;}
            next.push_back(r);
        }
        if(!hit)return false;
        for(int j=depth-1;j>0;--j){
            int e=selected[j];
            if((rows[witness[e]]&chosen).count()==1)continue;
            int found=-1;
            for(int r:incidence[e])if((rows[r]&chosen).count()==1){found=r;break;}
            if(found<0)return false;
            witness[e]=found;
        }
        selected[depth]=last;
        return true;
    }
