// Compare the total k on the root basis with equivalent root bases.
// Each may be used for a single cycle and an all-ordinary star,
// and for a middle basis of any equally long longest path.
unsigned equiv;
int firstsum;
void equivalent(){
    equiv=0;
    unsigned graph[12]{};
    for(int i=0;i<12;i++)for(int j=0;j<12;j++)
        if(i!=j&&(bases[i]&bases[j]))graph[i]|=1u<<j;
    if(kind==10){
        for(int i=1;i<12;i++)if(popcount(graph[i])==3)equiv|=1u<<i;
        return;
    }
    auto pair=[&](int i){
        array<int,2> a{};
        int j=0;
        for(unsigned v=graph[i];v;v&=v-1){
            int k=countr_zero(v),l=i,h=0;
            while(k!=i){
                h++;
                unsigned y=graph[k]&~(1u<<l);
                if(!y)break;
                l=k;k=countr_zero(y);
            }
            a[j++]=k==i?-h:h;
        }
        assert(j==2);
        if(a[0]>a[1])swap(a[0],a[1]);
        return a;
    };
    auto target=pair(0);
    for(int i=1;i<12;i++)if(popcount(graph[i])==2 && pair(i)==target)
        equiv|=1u<<i;
}
