// Count complete stable matchings directly from full strict rankings.
struct BlockingCheck {
    int male[8][8], female[8][8], mlen[8]{}, wlen[8]{};
    int compatible[8][8][8]{};
    BlockingCheck() {
        for (int i=0;i<8;++i) for (int j=0;j<8;++j) male[i][j]=female[i][j]=-1;
    }
    void visit(const Row &p) {
        for (int m=0;m<8;++m) {
            int w=p[m];
            if (male[m][w]>=0) continue;
            male[m][w]=mlen[m]++;
            female[w][m]=wlen[w]++;
        }
    }
    void complete() {
        for (int i=0;i<8;++i) {
            for (int j=0;j<8;++j)
                if (female[i][j]>=0) female[i][j]=wlen[i]-1-female[i][j];
            for (int j=0;j<8;++j) {
                if (male[i][j]<0) male[i][j]=mlen[i]++;
                if (female[i][j]<0) female[i][j]=wlen[i]++;
            }
        }
        for (int i=0;i<8;++i) for (int w=0;w<8;++w)
            for (int j=i+1;j<8;++j) for (int v=0;v<8;++v) {
                if (w==v) continue;
                if (male[i][v]<male[i][w] && female[v][i]<female[v][j]) continue;
                if (male[j][w]<male[j][v] && female[w][j]<female[w][i]) continue;
                compatible[i][w][j] |= 1<<v;
            }
    }
    int extend(int i,Row options) const {
        if (i==8) return 1;
        int total=0;
        for (int choices=options[i]; choices; choices &= choices-1) {
            int w=__builtin_ctz(choices);
            Row next=options;
            bool possible=true;
            for (int j=i+1;j<8;++j) {
                next[j] &= compatible[i][w][j];
                if (!next[j]) { possible=false; break; }
            }
            if (possible) total+=extend(i+1,next);
        }
        return total;
    }
};
