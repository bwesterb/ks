// Count pairs at the two decision points of Mini. Use one process per trial.
    long long sizes[10][512]{};
    std::vector<uint64_t> pieces;
    void observe(bool conflict){
        int sum=0;
        uint32_t twos=0;
        for(int i=0;i<n;++i){
            int d=__builtin_popcount(G[i]);
            sum+=d;
            if(d==2) twos|=1u<<i;
        }
        int m=sum/2;
        if(conflict){
            ++sizes[0][m];
            int more=0;
            for(int t=qh;t<tn;++t){
                int e=trail[t];
                if(!(e&1)&&(e>>1)<=ne)++more;
            }
            ++sizes[1][m+more];
            return;
        }
        ++sizes[2][m];
        int eligible=0;
        BITS(i,twos) if(av[i]&twos&~G[i])++eligible;
        ++sizes[3][m+__builtin_popcount(twos)-eligible/2];

        // Check a specified chain of subsets. Keep the lowest index on ties.
        static constexpr int ub[]={0,0,1,3,4,6,7,9,11,13,16,18,21,24,26,28,31,33,36};
        uint32_t all=(1u<<n)-1, keep=all, bestmask=0;
        int e=m,gap=99,largest=-1;
        for(int k=n;k>=10;--k){
            if(k<=18 && ub[k]-e<gap){
                gap=ub[k]-e;
                largest=k;
                bestmask=keep;
            }
            int best=n+1,v=-1;
            BITS(i,keep){
                int d=__builtin_popcount(keep&G[i]);
                if(d<best){best=d;v=i;}
            }
            keep^=1u<<v;
            e-=best;
        }
        ++sizes[4][128+gap];
        if(gap>1)return;
        ++sizes[5][largest+(gap==1?64:gap==0?0:128)];
        bool open=false;
        BITS(i,bestmask) if(av[i]&bestmask&~G[i])open=true;
        ++sizes[6][open];
        if(largest!=11 || gap!=1)return;
        uint64_t bits=0;
        BITS(i,bestmask) BITS(j,bestmask&((1u<<i)-1)) bits=(bits<<1)|((G[i]>>j)&1u);
        pieces.push_back(bits);

        // Recover further vertices by taking two known neighbours.
        int extra=0;
        keep=bestmask;
        for(;;){
            uint32_t old=keep;
            BITS(i,all^keep){
                int d=__builtin_popcount(G[i]&keep);
                if(d>=2){
                    keep|=1u<<i;
                    extra+=d-2;
                }
            }
            if(old==keep)break;
        }
        ++sizes[7][__builtin_popcount(keep)];
        ++sizes[8][extra];
        ++sizes[9][open];
    }
    void reportSizes(){
        for(int i=0;i<10;++i){
            fprintf(stderr,"SIZES %d",i);
            for(int j=0;j<512;++j)if(sizes[i][j])
                fprintf(stderr," %d=%lld",j-(i==4?128:0),sizes[i][j]);
            fprintf(stderr,"\n");
        }
        std::sort(pieces.begin(),pieces.end());
        for(size_t i=0,j;i<pieces.size();i=j){
            j=i+1;
            while(j<pieces.size() && pieces[j]==pieces[i])++j;
            fprintf(stderr,"PIECE %llu %zu\n",(unsigned long long)pieces[i],j-i);
        }
    }
