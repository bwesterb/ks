// Additional tests for a set of old rays with no bases of its own.
vector<m> forbidden;
m pConflict[N],option[N],classV[N];
// Supports in P of an additional ray are empty, a singleton,
// or a subset of the supports of a common normal of two old rays.
void oldblock(){
   for(int i=0;i<25;++i){
      auto [a,b,c,u]=L[i];
      for(int j=0;j<i;++j){
         if(!(valid[i][2]&bit(j)))continue;
         auto [x,y,z,v]=L[j];
         int A=b*z-c*y,B=c*x-a*z,C=a*y-b*x;
         m t=0;bool old=false;
         for(int h=0;h<25;++h){
            auto [d,e,f,r]=L[h];
            if(A*d+B*e+C*f==0)t|=bit(h);
            if(A*e==d*B&&A*f==d*C&&B*f==e*C)old=true;
         }
         if(!old)for(m s=t;s;s=(s-1)&t)if(popcount(s)>=2)forbidden.push_back(s);
      }
      forbidden.push_back(bit(i));
   }
   sort(forbidden.begin(),forbidden.end());forbidden.erase(unique(forbidden.begin(),forbidden.end()),forbidden.end());
   cerr<<"possible old supports "<<forbidden.size()<<endl;
}
unordered_map<m,vector<m>> support_cache;
// Minimal sets blocking every compatible activation of this class.
const vector<m>& covers(m live){
    auto [it,added]=support_cache.try_emplace(live);
    auto& ans=it->second;
    if(added){
       if(!live)ans.push_back(0);
       else for(m u:forbidden){
          m hit=0;each(i,u)hit|=occ[i];
          if(live&~hit)continue;
          bool ok=true;
          each(i,u){
             m a=0;
             each(j,u^bit(i))a|=occ[j];
             if(!(live&~a)){ok=false;break;}
          }
          if(ok)ans.push_back(u);
       }
    }
    return ans;
}
m active(m V){
    m live=0;
    for(auto r:lists[0]){
       m ok=Q24;
       each(i,r.un){
          m hit=V&bit(i)?Q24:occ[state[i]];
          ok&=r.p&bit(i)?hit:~hit;
       }
       live|=ok;
    }
    return live;
}
bool old_geometric(int slots,m used){

    for(int i=0;i<n;++i)if(pairB&bit(i))state[i]=state[countr_zero(partner[i])];
    for(int i=0;i<n;++i)if(state[i]>=13&&state[i]!=25)used|=bit(state[i]);
    if(popcount(used)+n>18)return false;
    m g[31]{};
    int u[25],h=13;
    for(int i=0;i<13;++i)u[i]=i;
    each(v,used)u[v]=h++;
    m old=(bit(13)-1)|used;
    each(i,old)each(j,old)if(!(valid[i][2]&bit(j))&&i!=j)g[u[i]]|=bit(u[j]);
    for(int i=0;i<n;++i){
        g[h+i]=adj[i]<<h;
        if(state[i]!=25){
           int t=u[state[i]];
           g[h+i]|=bit(t);g[t]|=bit(h+i);
        }
    }

    for(int q=0;q<slots;++q){
       int b=h+n+q;
       each(v,option[q]){g[b]|=bit(u[v]);g[u[v]]|=bit(b);}
       m A=classV[q];
       each(i,pairB)if(A&partner[i])A|=bit(i);
       each(j,A){g[b]|=bit(h+j);g[h+j]|=bit(b);}
    }
    for(int i=0;i<h+n+slots;++i)for(int j=0;j<i;++j){
       m a=g[i]&g[j];
       if(a&(a-1))return false;
    }
    ++interval_count;
    if(test_geometric.refuted(h+n+slots,g,1))return false;
    cout<<"HIT "<<n<<" "<<h<<" "<<pairA<<" "<<pairB;
    for(int i=0;i<n;++i)cout<<" "<<adj[i]<<","<<state[i];
    for(int q=0;q<slots;++q)cout<<" u"<<option[q]<<","<<classV[q];cout<<endl;
    return true;
}

// Assign one role class at a time to an additional support.
bool partition(m Z,m req,int k,m cs,int q){
    if(!req)return old_geometric(q,cs);
    if(k<=0)return false;
    int i=countr_zero(req);
    Z^=bit(i);
    m left=Z;
    each(j,Z)if(cmp[i][j])left^=bit(j);
    for(m a=left;;a=(a-1)&left){
       bool ok=true;
       each(j,a)each(h,a)if(cmp[j][h]&&j<h){ok=false;break;}
       m V=a|bit(i);
       if(ok){
          m clash=0;each(z,V)clash|=pConflict[z];
          for(m u:covers(active(V))){
             if(clash&u)continue;
             m used=cs|(u&~(bit(13)-1));
             int p=q+1;
             if(popcount(used)+n+p>18)continue;
             option[q]=u;classV[q]=V;
             if(partition(Z^a,req&~V,min(14-n-p,18-n-p-popcount(used)),used,p))return true;
          }
       }
       if(!a)break;
    }
    return false;
}
bool single_possible(m cs){
   m Z=0;
   each(i,full&~pairB)if(state[i]==25){
      Z|=bit(i);
      m clash=0;
      each(j,full&~pairB)if(state[j]!=25&&cmp[i][j]==2)clash|=bit(state[j]);
      pConflict[i]=clash;
   }
   return partition(Z,Z&(pairA|deg2),min(14-n,18-n-popcount(cs)),cs,0);
}
// Test if the distance restrictions already require too many supports.
bool enough(m D,int k){
   if(!D)return true;
   if(k<=0)return false;
   int i=countr_zero(D);
   m L=D^bit(i),others=L;
   each(a,L)if(cmp[i][a])others^=bit(a);
   for(m J=others;;J=(J-1)&others){
      bool ok=true;
      each(a,J)each(b,J)if(cmp[a][b]&&a<b){ok=false;break;}
      if(ok&&enough(L^J,k-1))return true;
      if(!J)break;
   }
   return false;
}
