// Build the signed six-base and seven-minus-one inputs to 057f.
#define SEVEN_LIBRARY
#include "seven.cpp"

int full_start;
void prepare_full() {
    prepare();
    full_start = int(forms.size());
    for(int z=0;z<512;z++) {
        Matrix m;
        for(int i=0;i<3;i++) for(int j=0;j<3;j++)
            m.a[i][j]=(z>>(3*i+j)&1)?1:-1;
        // An orthogonal matrix needs both signs in every product of rows.
        bool good=true;
        for(int i=0;i<3;i++) for(int j=0;j<i;j++) {
            int u=0,v=0;
            for(int k=0;k<3;k++) {
                int t=m.a[i][k]*m.a[j][k];
                u=min(u,t); v=max(v,t);
            }
            if(u==0 || v==0) good=false;
        }
        if(good) {
            m.finish();
            forms.push_back(m);
        }
    }
    assert(int(forms.size())==full_start+192);
}

bool last_triangle(int ab,int ac,int bc) {
    // BC has all entries nonzero. The three sign tests avoid its transpose.
    return product(ab,bc,ac) &&
           product(transpose_id[ab],ac,bc) &&
           product(bc,transpose_id[ac],transpose_id[ab]);
}

struct Signed : Pattern {
    void emit() const {
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++)
            cout<<mat[i][j]<<' ';
        cout<<'\n';
    }

    void list(int i=0,int j=1) {
        if(j==n) {emit(); return;}
        assert(i>=0 && i<j && j<7);
        if(i==5 && j==6) {
            for(int k=full_start;k<int(forms.size());k++) {
                bool ok=true;
                for(int l=0;l<i && ok;l++)
                    ok=last_triangle(mat[l][i],mat[l][j],k);
                if(ok) {mat[i][j]=k; emit();}
            }
            return;
        }
        Bits mask=i==0?root[type(i,j)]:~Bits(0);
        if(j==1) mask&=-mask;
        for(int k=0;k<i;k++) mask&=allowed[mat[k][i]][mat[k][j]][type(i,j)];
        while(mask) {
            int b=__builtin_ctz(mask);
            mask&=mask-1;
            mat[i][j]=32*type(i,j)+b;
            bool ok=true;
            for(int k=i+1;k<j && ok;k++) {
                if(k==5 && j==6) continue;
                Bits h=~Bits(0);
                for(int l=0;l<=i;l++) h&=allowed[mat[l][k]][mat[l][j]][type(k,j)];
                ok=h!=0;
            }
            if(!ok) continue;
            if(i+1==j) list(0,j+1); else list(i+1,j);
        }
    }

    // Treat 5 and 6 as sharing temporarily just to canonicalise their
    // unordered pair. Their mutual slots are dummy labels entered last.
    void attach(const set<string>& six,set<string>& out,int i=0,int next=0) {
        assert(0<=i && i<=5);
        if(i==5) {
            Pattern p=*this;
            p.n=6; p.sharing=false;
            for(int k=0;k<5;k++) {
                p.slot[k][5]=slot[k][6];
                p.slot[5][k]=slot[6][k];
            }
            if(!six.count(p.canonical())) return;
            string code=canonical();
            code[5*7+6]=code[6*7+5]='.';
            out.insert(code);
            return;
        }
        for(int a=0;a<3;a++) for(int b=0;b<=min(next,2);b++) {
            slot[i][6]=a; slot[6][i]=b;
            if(!good(6,i,5)) continue;
            bool square=false;
            if(same(i,5,6)) {
                for(int j=0;j<i;j++)
                    if(same(j,5,6) && same(5,i,j) && same(6,i,j)) square=true;
            }
            if(!square) attach(six,out,i+1,max(next,b+1));
        }
    }
};

set<string> six_signs() {
    set<string> prev={"-"};
    for(int n=2;n<=6;n++) {
        set<string> out;
        for(const string& code:prev) {
            Pattern x;
            x.n=n-1; x.decode(code); x.n=n;
            x.extend(out);
        }
        prev.swap(out);
    }
    assert(prev.size()==186);
    return prev;
}

set<string> seven_choices() {
    set<string> six,out;
    string code;
    while(cin>>code) six.insert(code);
    assert(six.size()==85);
    for(const string& s:six) for(int i=0;i<6;i++) {
        Signed y;
        y.n=6; y.decode(s); y.n=7; y.sharing=true;
        for(int j=0;j<6;j++) swap(y.slot[i][j],y.slot[5][j]);
        for(int j=0;j<6;j++) swap(y.slot[j][i],y.slot[j][5]);
        y.attach(six,out);
    }
    return out;
}

int main(int argc,char** argv) {
    assert(argc==2 && (string(argv[1])=="6" || string(argv[1])=="7"));
    bool seven=string(argv[1])=="7";
    prepare_full();
    set<string> patterns=seven?seven_choices():six_signs();
    cerr<<"Slot patterns "<<patterns.size()<<'\n';
    for(const string& s:patterns) {
        cout<<"# "<<s<<'\n';
        Signed x;
        x.n=seven?7:6;
        x.decode(s);
        x.list();
    }
}
