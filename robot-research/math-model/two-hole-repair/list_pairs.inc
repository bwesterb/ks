// A weight-two ray can also have both its available occurrences
// outside the full triples. Find the required number of pairs.
bool choosePairs(int left,Mask allow,array<uint8_t,19> need,const Graph &g){
    if(!left)return true;
    while(allow){
        int i=first(allow);allow^=bit(i);
        if(!need[i])continue;
        --need[i];
        Mask options=g[i]&allow;
        for(Mask p=options;p;p&=p-1){
            int j=first(p);
            if(!need[j]||(g[i]&g[j]))continue;
            --need[j];
            if(choosePairs(left-1,allow,need,g))return true;
            if(need[i]&&left>=2)for(Mask h=p&(p-1);h;h&=h-1){
                int k=first(h);
                if(!need[k]||(g[i]&g[k]))continue;
                --need[k];
                if(choosePairs(left-2,allow,need,g))return true;
                ++need[k];
            }
            ++need[j];
        }
    }
    return false;
}
bool lists(const Graph &g){
    array<uint8_t,19> need{};
    int sum=0;
    for(int i=0;i<19;i++){
        int c=0;
        for(Mask u=g[i];u;u&=u-1)c+=bool(g[first(u)]&g[i]);
        assert(!(c%2)&&c<=2*w[i]);
        need[i]=w[i]-c/2;
        sum+=c/2;
    }
    assert(!(sum%3));
    int t=sum/3;
    return 4<=t&&t<=6&&choosePairs(13-2*t,bit(19)-1,need,g);
}
