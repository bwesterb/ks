// In plane i the relevant weights are occurrences in bases avoiding
// axis i and all its neighbours. Count each ray only up to two times.
// This is a lower bound sufficient for both tests below.
Mask repeated[4], octant[4], active[4];

void budget_init(const Pattern& p) {
    for(int c=0;c<4;c++) octant[c]=0;
    for(int x=0;x<n;x++) octant[p.colour[x]]|=bit(x);
    for(int i=1;i<=3;i++) {
        assert(p.edges[i].size()<=2);
        repeated[i]=active[i]=0;
        auto add=[&](Mask a) {
            repeated[i]|=a&active[i];
            active[i]|=a;
        };
        for(Mask a:p.triples)add(a);
        for(int j=1;j<=3;j++)if(i!=j)for(Mask a:p.edges[j])add(a);
    }
}

// Necessary conditions for fitting all forced projection classes in the
// available coordinate planes. Calls select() only on forward
// consequences of this bound and the current node's forced relations.
bool budget(const Pattern& p,State& h) {
    // With one absent axis the budget can increase by one only
    // for even n, and only if its plane has no non-axis normals.
    int maximum=(27-n)/2;
    if(n%2==0)for(int i=1;i<=3;i++) {
        int x=0;
        while(x<n && h.same[i][x]==bit(x))x++;
        if(x==n) {
            maximum++;
            break;
        }
    }
    int lower[4]{}, total=0;
    int at_one[4]{-1,-1,-1,-1},at_two[4]{-1,-1,-1,-1};
    for(int i=1;i<=3;i++) {
        int side=p.edges[i].size();
        auto count=[&](Mask c) {
            return popcount(active[i]&c)+popcount(repeated[i]&c);
        };
        // With five untouched bases the quadrant weights are bounded
        // entrywise by (2,1,1,1), up to a permutation.
        // With four untouched bases all weights are at most one.
        auto fits=[&](Mask c) {
            if(!side)return true;
            int two=0;
            for(int q=0;q<4;q++) {
                int w=count(octant[q]&c);
                if(w>3-side)return false;
                two+=(w==2);
            }
            return two<=1;
        };
        Mask sets[Limit];
        int k=0;
        for(Mask x=bit(n)-1;x;) {
            int v=countr_zero(x);
            Mask c=h.same[i][v];
            x^=c;
            if(c==bit(v) && !(c&repeated[i]) && side<2)continue;
            if(!fits(c))return false;
            Mask pos=octant[0]|octant[i];
            // A mixed class already uses a pair. A one-sided class
            // exceeding t-4 occurrences also needs its opposite mate.
            bool obligate=(c&pos)&&(c&~pos);
            if(count(c)>2-side)obligate=true;
            // At 17 interiors every present normal has a mate.
            if(n==17)for(Mask e:p.edges[i])if(c&e)obligate=true;
            if(obligate)sets[k++]=c;
        }
        // K=5 forces at least one pair in every plane. Distinct
        // compulsory classes may occupy the same pair only if every
        // cross relation between them can be imposed.
        int need=(k>0 || maximum==5);
        if(side==2) {
            // Four untouched bases, all interiors, force three pairs.
            if(maximum==5)return false;
            need=3;
        }
        if(k>1)at_one[i]=index_of(i,countr_zero(sets[0]),countr_zero(sets[1]));
        auto compatible=[&](Mask a,Mask b) {
            if(!fits(a|b))return false;
            for(Mask x=a;x;x&=x-1)for(Mask y=b;y;y&=y-1) {
                int e=index_of(i,countr_zero(x),countr_zero(y));
                if(!h.free.has(e)||!h.allowed(p,e))return false;
            }
            return true;
        };
        // Insert edges of the incompatibility graph in order.
        // Look for cliques through size four as each edge is added.
        Mask different[Limit]{};
        for(int a=0;a<k;a++)for(int b=0;b<a;b++)if(!compatible(sets[a],sets[b])) {
            Mask shared=different[a]&different[b];
            if(shared) {
                if(maximum==5)return false;
                need=max(need,3);
                for(Mask z=shared;z;z&=z-1)if(different[countr_zero(z)]&shared) {
                    if(maximum<7)return false;
                    need=4;
                }
            }
            different[a]|=bit(b);
            different[b]|=bit(a);
            need=max(need,2);
        }
        if(need==2)for(int a=0;a<k;a++)if(popcount(different[a])>=2) {
            int b=countr_zero(different[a]),c=countr_zero(different[a]&~bit(b));
            at_two[i]=index_of(i,countr_zero(sets[b]),countr_zero(sets[c]));
            break;
        }
        lower[i]=need;
        total+=need;
        if(total>maximum)return false;
    }
    for(int i=1;i<=3;i++) {
        // Each other two planes use at least three pairs together.
        // With one pair left all classes coincide. With two pairs
        // left all neighbours of any fixed class coincide.
        int upper=maximum-max(3,total-lower[i]);
        int e=upper==1?at_one[i]:(upper==2?at_two[i]:-1);
        if(e>=0) {
            if(!h.free.has(e)||!h.allowed(p,e)||!h.select(p,e))return false;
            return budget(p,h);
        }
    }
    return true;
}
