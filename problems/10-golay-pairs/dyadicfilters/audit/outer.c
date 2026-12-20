/* Same outside-in search as series.py, with scalar C lag evaluation.
 * A= +e_1, B= -e_1, C=+e_2, D= -e_2. Labels differ by bit 0
 * for a sign flip and by bit 1 for an axis swap. */
#include <stdio.h>
#include <stdlib.h>
static const int dot[4]={1,-1,0,0};
static int n;
static unsigned w[20];
static int lag(int j) {
    int s=0;
    for (int i=0;i+j<n;++i) s+=dot[w[i]^w[i+j]];
    return s;
}
static void visit(int k) {
    if (k==n/2) {
        for(int j=n/2-1;j>0;--j) if(lag(j))return;
        for(int j=0;j<n;++j)putchar('A'+w[j]);
        putchar('\n');
        return;
    }
    int t=n-1-k;
    int interior=0;
    for (int i=1;i<k;++i) interior+=dot[w[i]^w[t+i]];
    for(unsigned axis=0;axis<(k?4:1);++axis) {
        w[k]=axis;
        for (unsigned flip=0;flip<2;++flip) {
            w[t]=axis^2^flip;
            if (!k || interior+dot[w[0]^w[t]]+dot[w[k]^w[n-1]]==0)visit(k+1);
        }
    }
}
int main(int argc,char **argv){
    if (argc!=2)return 1;
    n=atoi(argv[1]);
    if (n<2||n>20||n%2)return 1;
    visit(0);
    return 0;
}
