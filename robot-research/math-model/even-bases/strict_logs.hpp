// 057zzba. Exact elimination for homogeneous equalities and strict
// inequalities. A row stands for x[a]+x[b]-x[c]-x[f], with x[0]=0.
#pragma once
#include <numeric>

namespace {
struct StrictLogs {
    static constexpr int M=31*30/2;
    static constexpr int limit=1<<26;
    struct Row { int a,b,c,f; };
    int m=0;
    vector<Row> eq,gt;

    // At all times x[i] = sum_j H[i][j] y[j] / d for current coordinates
    // y[j]. Column labels j are the original free variable indices.
    int H[M+2][M+2]{},col[M+1]{},basic[M+1]{};
    int h=0,d=1;

    // Integer echelon form, choosing the last nonzero column.
    bool quotient() {
        vector<vector<pair<int,int>>> piv(m+1);
        for (auto R:eq) {
            int a[M+1]{};
            a[R.a]++; a[R.b]++; a[R.c]--; a[R.f]--;
            int k=max({R.a,R.b,R.c,R.f});
            for (; k>0; k--) {
                if (!a[k]) continue;
                if (piv[k].empty()) {
                    for (int j=k; j>=1; j--) if (a[j]) piv[k].push_back({j,a[j]});
                    break;
                }
                int u=piv[k][0].second, v=a[k];
                long long t[M+1];
                for (int j=1; j<=k; j++) t[j]=1LL*a[j]*u;
                for (auto [j,w]:piv[k]) t[j]-=1LL*w*v;
                long long g=0;
                for (int j=1; j<=k; j++) if (t[j]) g=gcd(g,t[j]);
                if (!g) break;
                for (int j=1; j<=k; j++) {
                    long long z=t[j]/g;
                    if (abs(z)>limit) return false;
                    a[j]=int(z);
                }
            }
        }
        // Back substitute, clearing denominators. Row m+1 tracks an
        // auxiliary objective used only to choose the next pivot.
        for (int i=1; i<=m; i++) {
            if (piv[i].empty()) {
                col[++h]=i;
                basic[i]=i-1;
                H[i][i]=d;
                H[m+1][i]=(3+(117*i)%157)*d;
                continue;
            }
            int p=piv[i][0].second;
            long long t[M+1], z=abs(p);
            for (int l=1; l<=h; l++) {
                int j=col[l];
                long long u=0;
                for (auto [k,w]:piv[i]) if (k<i) u-=1LL*w*H[k][j];
                t[j]=u;
                z=gcd(z,u);
            }
            int factor=abs(p)/z;
            if (factor>1) {
                if (1LL*d*factor>limit/160) return false;
                d*=factor;
                for (int k=1; k<i; k++) for (int l=1; l<=h; l++) {
                    int j=col[l];
                    long long u=1LL*H[k][j]*factor;
                    if (abs(u)>limit) return false;
                    H[k][j]=int(u);
                }
                for (int l=1; l<=h; l++) H[m+1][col[l]]*=factor;
            }
            for (int l=1; l<=h; l++) {
                int j=col[l];
                long long u=t[j]/z*(p<0 ? -1 : 1);
                if (abs(u)>limit) return false;
                H[i][j]=int(u);
            }
        }
        return true;
    }

    // Replace positive coordinate y[j] by the strict row r/d, again
    // a positive coordinate. Clear denominators before storing integers.
    bool pivot(int j, int* r) {
        int u=r[j];
        assert(u>0);
        r[j]-=d;
        long long common=1LL*u*d;
        for (int i=1; i<=m+1 && common>1; i++) {
            int v=H[i][j];
            if (!v && u%common==0) continue;
            for (int l=1; l<=h && common>1; l++) {
                int q=col[l];
                long long z=1LL*u*H[i][q]-1LL*v*r[q];
                if (z%common) common=gcd(common,z);
            }
        }
        if (1LL*u*d/common>limit) return false;
        for (int i=1; i<=m+1; i++) {
            int v=H[i][j];
            if (!v && common==u) continue;
            for (int l=1; l<=h; l++) {
                int q=col[l];
                long long z=1LL*u*H[i][q]-1LL*v*r[q];
                if (!z) H[i][q]=0;
                else {
                    assert(z%common==0);
                    z/=common;
                    if (abs(z)>limit) return false;
                    H[i][q]=int(z);
                }
            }
        }
        d=int(1LL*u*d/common);
        return true;
    }

    // Only the return with no positive entry is a contradiction.
    bool impossible() {
        assert(m<=M);
        if (!quotient()) return false;
        for (int steps=0; steps<2000; steps++) {
            long long x[M+1]{};
            for (int i=1; i<=m; i++)
                for (int k=1; k<=h; k++) x[i]+=H[i][col[k]];
            int f=0;
            for (; f<int(gt.size()); f++) {
                auto [a,b,c,t]=gt[f];
                if (x[a]+x[b]-x[c]-x[t]<d) break;
            }
            if (f==int(gt.size())) return false;
            auto [a,b,c,t]=gt[f];
            int r[M+1], j=0;
            for (int k=1; k<=h; k++) {
                int i=col[k];
                r[i]=H[a][i]+H[b][i]-H[c][i]-H[t][i];
                if (r[i]<=0) continue;
                if (!j) {
                    j=i;
                    continue;
                }
                long long z=1LL*H[m+1][i]*r[j]-1LL*H[m+1][j]*r[i];
                if (z<0 || (z==0 && basic[i]<basic[j])) j=i;
            }
            if (!j) return true;
            basic[j]=f;
            if (!pivot(j,r)) return false;
        }
        return false;
    }
};
}
