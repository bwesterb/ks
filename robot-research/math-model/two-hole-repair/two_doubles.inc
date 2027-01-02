        // The two isolated double lists at a selected full basis
        // cannot have any perpendicular cross contact.
        auto isolated = [&](int i) {
            if(popcount(groups[i])!=2) return false;
            for(Mask a=groups[i];a;a&=a-1)
                if(support[first(a)]!=bit(i)) return false;
            return true;
        };
        vector<int> witnesses;
        for(int i=0;i<t;i++) if(isolated(i)) {
            for(int j=0;j<i;j++) if(isolated(j)) {
                int w=++variables;
                witnesses.push_back(w);
                for(Mask a=groups[i];a;a&=a-1)
                    for(Mask b=groups[j];b;b&=b-1) {
                        int e=edge[first(a)][first(b)];
                        if(e) { sat.add(-w); sat.add(-e); sat.add(0); }
                    }
            }
        }
        assert(!witnesses.empty());
        for(int w:witnesses) sat.add(w);
        sat.add(0);
