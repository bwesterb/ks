# a orthogonal to b, in different bases with only single rays: sup over the two angles of P(a largest in its base and b largest in its)
import numpy as np
N=200000;i=np.arange(N)+.5;z=1-2*i/N;p=np.pi*(1+5**.5)*i;r=np.sqrt(1-z*z);x,y,z=r*np.cos(p),r*np.sin(p),z
A=np.radians(np.arange(0,90,3)); M=lambda s,t:[np.abs(s)>=np.maximum(np.abs(np.cos(a)*t+np.sin(a)*z),np.abs(-np.sin(a)*t+np.cos(a)*z)) for a in A]
Ma=np.array(M(x,y),np.float32);Mb=np.array(M(y,x),np.float32);P=Ma@Mb.T/N;j=np.unravel_index(P.argmax(),P.shape);print('p* singles %.4f at'%P.max(),np.degrees(A[list(j)]),'min %.4f'%P.min())
