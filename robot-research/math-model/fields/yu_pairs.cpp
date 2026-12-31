// Yu-Oh 13 as poles for at most six disjoint pairs, see 049r.
// Read all square-free graphs without isolates on 2 through 12 vertices.
// Reuse the graph reader and the first thirteen integer poles from 049n.
#define CK_BOUNDARY_LIBRARY
#include "ck_boundary.cpp"
using z=__int128;
struct X{ll a,b,c;};
X turn(X x,V p){return {x.b*p.z-x.c*p.y,x.c*p.x-x.a*p.z,x.a*p.y-x.b*p.x};}
X turn(X x,X p){return {x.b*p.c-x.c*p.b,x.c*p.a-x.a*p.c,x.a*p.b-x.b*p.a};}
ll pd(X x,X p){return x.a*p.a+x.b*p.b+x.c*p.c;}
bool nz(X x){return x.a||x.b||x.c;}
X low(X v){
 ll a=gcd(gcd(v.a,v.b),v.c);if(!a)return v;
 return {v.a/a,v.b/a,v.c/a};
}
// s*a + t*b gives the ray, in a common projective parameter (s:t).
struct L{X a,b;};
L v[12];
L rot(L x,V p){return {turn(x.a,p),turn(x.b,p)};}
// Primitive coefficients on s^2, st, t^2 for orthogonality.
X sq(L u,L w){return low({pd(u.a,w.a),pd(u.a,w.b)+pd(u.b,w.a),pd(u.b,w.b)});}
int y[12],mate[12];
long long ng[7],nm[7],nt[7],al[7],pro[7],ir[7],fr[7];
int size0;
string word;
bool indep(m available,int wanted){
 if(!wanted)return true;
 while(popcount(available)>=wanted){
   int v=countr_zero(available);available^=bit(v);
   if(indep(available&~g[v],wanted-1))return true;
 }
 return false;
}
void test(){
 int m0=size0;
 ++nt[m0];
 X ref{},pt{};
 // A pair of independent forms forces their common solution to
 // lie at the rational point pt on the conic a*c=b*b.
 for(int i=0;i<n;++i)each(j,g[i]&(bit(i)-1)){
   X q=sq(v[i],v[j]);
   if(!nz(q))continue;
   if(z(q.b)*q.b<4*z(q.a)*q.c)return;
   if(nz(ref)){
     X h=low(turn(q,ref));
     if(z(h.b)*h.b!=z(h.a)*h.c)return;
     if(nz(h))pt=h;
   }else ref=q;
 }
 ++al[m0];
 // Recheck all graph edges and nonedges at a rational root.
 auto valid=[](ll s,ll t){
   ll b=gcd(s,t);s/=b;t/=b;
   X result[12];
   for(int i=0;i<n;i++){
     auto [h,j]=v[i];
     X x=low({h.a*s+j.a*t,h.b*s+j.b*t,h.c*s+j.c*t});result[i]=x;
     if(!nz(x))return false;
     for(int z=0;z<13;z++){
       V p=core[z];
       if((z==y[i])!=(!pd(x,{p.x,p.y,p.z})))return false;
     }
     for(int l=0;l<i;l++){
       if(!nz(turn(x,result[l]))||(!pd(x,result[l])!=bool(g[i]&bit(l))))return false;
     }
   }
   return true;
 };
 bool irrational=false;
 if(nz(pt)){
   if(!valid(pt.a?pt.a:0,pt.a?pt.b:1))return;
 }else if(nz(ref)){
   ++ir[m0];
   ll D=ref.b*ref.b-4*ref.a*ref.c;
   ll w=llround(sqrtl(D));
   assert(w>=0&&w*w<=D+w&&D<(w+1)*(w+1));
   if(w*w>D)--w;
   assert(w*w<=D&&D<(w+1)*(w+1));
   if(!ref.a){
     if(!valid(1,0)&&(!ref.b||!valid(-ref.c,ref.b)))return;
   }else if(w*w==D){
     if(!valid(w-ref.b,2*ref.a)&&!valid(-w-ref.b,2*ref.a))return;
   }else{
     // A quadratic vanishes at this irrational root iff its
     // coefficient triple is proportional to ref. Test also the
     // three components of the cross product to require distinctness.
     irrational=true;
     for(int i=0;i<n;++i){
       auto [a,b]=v[i];
       for(int u=0;u<13;u++){
         V p=core[u];
         X h{p.x,p.y,p.z};
         if((y[i]==u)!=(!pd(h,a)&&!pd(h,b)))return;
       }
       for(int j=0;j<i;++j){
         if(!nz(turn(sq(v[i],v[j]),ref))!=bool(g[i]&bit(j)))return;
         X l=turn(a,v[j].a),q=turn(a,v[j].b),t=turn(b,v[j].a),r=turn(b,v[j].b);
         if(!nz(turn(X{l.a,q.a+t.a,r.a},ref))&&!nz(turn(X{l.b,q.b+t.b,r.b},ref))&&!nz(turn(X{l.c,q.c+t.c,r.c},ref)))return;
       }
     }
   }
 }else ++fr[m0];
 ++pro[m0];
 assert(irrational&&m0==6&&word=="K?CaCCG@I_sC");
 assert(ref.b*ref.b-4*ref.a*ref.c==12);
 int count[13]={};
 for(int i=0;i<n;++i)++count[y[i]];
 for(int i=0;i<13;++i){
   int h=dot(core[i],core[i]);
   assert(h==1?(count[i]==0||count[i]==4):count[i]==(h==3?2:0));
 }
 if(pro[m0]<=8){
   cerr<<"possible "<<word;
   for(int i=0;i<n;i++)cerr<<" "<<y[i];
   cerr<<" ref "<<ref.a<<" "<<ref.b<<" "<<ref.c<<"\n";
 }
}
void place(m seen){
 if(seen==U){test();return;}
 int best=-1,w=-1;
 each(i,U^seen){
    int h=popcount(g[i]&seen)*100+popcount(g[mate[i]]&seen)*10+popcount(g[i]);
    if(h>w){best=i;w=h;}
 }
 int i=best,j=mate[i];
 assert(!seen||(g[i]&seen));
 for(int a=0;a<13;a++){
   // The signed coordinate permutations are transitive in each
   // of the three pole types.
   if(!seen&&a!=0&&a!=1&&a!=4)continue;
   V p=core[a];
   bool ok=true;
   each(q,seen){
      if(((g[i]|g[j])&bit(q))&&(a==y[q]||!dot(p,core[y[q]]))){ok=false;break;}
      if((g[q]&(g[i]|g[j]))&&a==y[q]){ok=false;break;}
   }
   if(!ok)continue;
   if(!seen){
      V r=cross(p,core[p.x?0:8]),t=cross(p,r);
      v[i]={{r.x,r.y,r.z},{t.x,t.y,t.z}};
   }else v[i]=rot(v[countr_zero(g[i]&seen)],p);
   v[j]=rot(v[i],p);y[i]=y[j]=a;
   place(seen|bit(i)|bit(j));
 }
}
void match(m left){
 if(!left){++nm[size0];place(0);return;}
 int i=countr_zero(left);
 each(j,left&g[i]){
    // An internal common neighbour would coincide with the pole.
    if(g[i]&g[j])continue;
    if(!indep(U^bit(i)^bit(j),size0-1))continue;
    mate[i]=j;mate[j]=i;match(left^bit(i)^bit(j));
 }
}
int main(){
 while(cin>>word){
   if((word[0]-63)%2)continue;
   prepare(word);size0=n/2;
   if(indep(U,size0))continue;
   bool ok=true;each(i,U)if(popcount(g[i])<2)ok=false;
   m r=1;
   for(int i=0;i<n;i++)each(j,r)r|=g[j];
   if(!ok||r!=U)continue;
   ++ng[size0];match(U);
 }
 for(int t=1;t<=6;t++){
   cout<<t<<" "<<ng[t]<<" "<<nm[t]<<" "<<nt[t]<<" "<<al[t]<<" "<<ir[t]<<" "<<pro[t]<<endl;
   assert(fr[t]==0&&pro[t]==(t==6?8:0));
 }
}
