// Member of the record in ../flat-cycles/rooted.cpp.
// Component code: path on k vertices = k, cycle on k vertices = k+12.
// Single digits 1 to 9, then A, B, C ... . Largest first.
    bool desired(){
        unsigned graph[12]{};
        auto join=[&](int i,int j){
            graph[i]|=1<<j;graph[j]|=1<<i;
        };
        join(11,9);join(11,10);
        for(int i=0;i<9;i++){
            graph[i]=adj[i];
            if(label[i]&&!normal[i])join(8+label[i],i);
        }
        for(unsigned v:graph)if(popcount(v)>2)return false;
        int dist[2]{},ring=0;
        for(int b=0;b<2;b++){
            int y=11,v=9+b;
            while(v!=11){
                ++dist[b];
                unsigned next=graph[v]&~(1u<<y);
                if(!next)break;
                y=v;v=countr_zero(next);
            }
            if(v==11)ring=dist[b]+1;
        }
        if(!ring&&abs(dist[0]-dist[1])>1)return false;
        int root=ring ? ring+12 : dist[0]+dist[1]+1;
        string key;
        for(unsigned left=(1u<<12)-1;left;){
            unsigned part=left&-left;
            bool cycle=true;
            for(unsigned todo=part;todo;){
                int j=countr_zero(todo);todo&=todo-1;
                todo|=graph[j]&~part;
                part|=graph[j];
                if(popcount(graph[j])!=2)cycle=false;
            }
            left&=~part;
            int k=popcount(part)+12*cycle;
            if(k>root)return false;
            key.push_back("0123456789ABCDEFGHIJKLMNO"[k]);
        }
        sort(key.rbegin(),key.rend());
        return key==target;
    }
