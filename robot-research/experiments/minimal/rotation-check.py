import random,math
dot=lambda a,b:sum(x*y for x,y in zip(a,b)); cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def u(v): s=math.sqrt(dot(v,v)); return tuple(x/s for x in v)
rnd=lambda:u([random.gauss(0,1) for _ in 'abc'])
bad=0;worst=0
for _ in range(100000):
    a1,a2,b1,b2=rnd(),rnd(),rnd(),rnd(); cA,cB=abs(dot(a1,a2)),abs(dot(b1,b2))
    if cB>cA: a1,a2,b1,b2,cA,cB=b1,b2,a1,a2,cB,cA       # now angle B >= angle A
    p=u(cr(a1,rnd())); q=cr(a1,p); al=min((p,q),key=lambda t:abs(dot(t,a2)))
    # want unit w with w.a2=0 and |w.al|=cB; then the rotation b1->al, b2->w exists
    e=cr(a2,al); 
    if math.sqrt(dot(e,e))<1e-9: continue
    e=u(e); f=cr(e,a2); s=dot(al,f)                      # plane a2^perp = span(e,f), al.e=0
    if abs(s)<cB-1e-12: bad+=1; continue
    c=cB/s; w=tuple(c*x+math.sqrt(max(0,1-c*c))*y for x,y in zip(f,e))
    worst=max(worst,abs(dot(w,a2)),abs(dot(w,al)-cB),abs(dot(al,a1)))
print('failures',bad,'largest error',worst)
