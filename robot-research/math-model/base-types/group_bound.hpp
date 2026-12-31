// At most one neighbour in G for each active vertex outside G.
    int cross_bound=36;
    void bound_groups(int shared) {
        cross_bound=36;
        for (int j=0; j<labels; ++j) {
            Mask G=0;
            for (int i=0; i<2*k; ++i) if(group[i]==j) G|=bit(i);
            int h=size_of(G)/2;
            int rest=(9-h)*(8-h)/2 - shared + h*(h-1)/2;
            int cross=n-2*h;
            for (int i=0; i<n; ++i) {
                int m=r[i]-!!(G&bit(i));
                rest-=m*(m-1)/2;
                if (!(G&bit(i)) && r[i]==1 && (G&bare[i])) --cross;
            }
            cross_bound=std::min(cross_bound,cross+rest);
        }
    }
