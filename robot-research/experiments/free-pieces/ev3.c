// ev3.c: evaluate a configuration of units (modes as in free3.c) on a fine Fibonacci grid.  usage: ev3 N G mode file
// prints g = max_u min_i h_i(u) in degrees (<= 0: grid covered; h is 1-Lipschitz in u), uncovered fraction
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int c,char**v){int N=atoi(v[1]),G=atoi(v[2]),mode=atoi(v[3]);
 static const int OCT[6][9]={{1,7},{8,7,6,5,4,3,2,1,0},{2,7,6},{4,7,6,5,4},{4,7,4,2,1},{2,7,0}};int nso=OCT[mode][0];double so[8][3];
 for(int k=0;k<nso;k++){int o=OCT[mode][k+1];so[k][0]=(o&4)?1:-1;so[k][1]=(o&2)?1:-1;so[k][2]=(o&1)?1:-1;}FILE*f=fopen(v[4],"r");double (*R)[9]=malloc(sizeof(*R)*N);
 for(int i=0;i<N;i++)for(int t=0;t<9;t++)if(fscanf(f,"%lf",&R[i][t])!=1)return 1;
 const double D=57.29577951308232;double g=-99;long unc=0;double wp[3]={0,0,0};
 for(int u=0;u<G;u++){double z=1-(2*u+1.0)/G,r=sqrt(1-z*z),ph=u*2.39996322972865332;double p[3]={r*cos(ph),r*sin(ph),z};double best=999;
  for(int i=0;i<N;i++){double a[3];for(int j=0;j<3;j++){a[j]=R[i][3*j]*p[0]+R[i][3*j+1]*p[1]+R[i][3*j+2]*p[2];if(a[j]>1)a[j]=1;if(a[j]<-1)a[j]=-1;}
    for(int k=0;k<nso;k++){double h=-999;for(int j=0;j<3;j++){double th=acos(so[k][j]*a[j])*D;if(45-th>h)h=45-th;if(th-90>h)h=th-90;} if(h<best)best=h;}}
  if(best>0)unc++; if(best>g){g=best;wp[0]=p[0];wp[1]=p[1];wp[2]=p[2];}}
 printf("%s N %d G %d g %.4f deg unc %.6f worst %.4f %.4f %.4f\n",v[4],N,G,g,unc/(double)G,wp[0],wp[1],wp[2]);return 0;}
