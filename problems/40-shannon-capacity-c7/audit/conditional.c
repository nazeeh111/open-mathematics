
/* Check every pair of marked products. The input relation records physical
   contact, with all marks treated as freely chosen within their roles. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef NDEBUG
#error "Run with assertions"
#endif

int main(void) {
    unsigned int n,m;
    assert(scanf("%u%u",&n,&m)==2 && n>1 && m>0 && m<65536 && n<100000);
    int required[5][5];
    for (int i=0;i<5;i++) for(int j=0;j<5;j++) {
        assert(scanf("%d", &required[i][j])==1);
        assert(required[i][j]==0 || required[i][j]==1);
        if(i==j) assert(required[i][j]);
        if(i>j) assert(required[i][j]==required[j][i]);
    }
    char *contact=malloc((size_t)m*m);
    int (*a)[6]=calloc(n,sizeof(*a));
    assert(contact && a);
    for (unsigned i=0;i<m;i++) for(unsigned j=0;j<m;j++) {
        char x;
        assert(scanf(" %c",&x)==1 && (x=='0' || x=='1'));
        contact[i*m+j]=(x=='1');
        if(i>j) assert(contact[i*m+j]==contact[j*m+i]);
    }
    for(unsigned i=0;i<n;i++){
        for(int j=0;j<6;j++)assert(scanf("%d",&a[i][j])==1);
        assert(a[i][0]>=0 && a[i][0]<5);
        for(int j=1;j<4;j++)assert(a[i][j]>=0 && (unsigned)a[i][j]<m);
        assert(!a[i][5] || a[i][4]);
    }
    long long counts[6]={0};
    for(unsigned i=0;i<n;i++)for(unsigned j=0;j<i;j++){
        int w=5;
        for(int k=1;k<=3;k++)
            if(!contact[a[i][k]*m+a[j][k]]) { w=k-1; break; }
        if(w==5){
            for(int k=4;k<=5;k++){
                int u=a[i][k],v=a[j][k];
                if(u==v) continue;
                if(u==-v) w=k-1;
                break;
            }
        }
        if(w==5 && required[a[i][0]][a[j][0]]){
            fprintf(stderr,"missing witness for %u %u\n",j,i);
            return 1;
        }
        counts[w]++;
    }
    for(int j=0;j<6;j++) printf("%lld%c",counts[j],j==5?'\n':' ');
    free(a);free(contact);
    return 0;
}
