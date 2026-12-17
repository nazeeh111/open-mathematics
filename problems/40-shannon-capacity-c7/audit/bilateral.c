/* Scan the required pairs of two blocks with supply and request tags.
   Input per row: block, three states, then for each of the two sides
   two ordered signed supply tags and three signed requests by slot. */
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <stdint.h>
#ifdef NDEBUG
#error "Assertions must be enabled"
#endif
typedef struct {
    int offer[2], request[3];
} side;
typedef struct {
    int block, states[3];
    side tags[2];
} row;
static int opposite(int a,int b) {return a && a==-b;}
static int witness(const side *a,const side *b) {
    for(int s=0;s<3;++s) {
        if(opposite(a->request[s],b->request[s]))return 1+s;
    }
    for(int t=0;t<2;++t) {
        int x=a->offer[t],y=b->offer[t];
        if(x!=y)return opposite(x,y)?4+t:0;
    }
    return 0;
}
static int number(int lo,int hi) {
    int n;
    assert(scanf("%d",&n)==1 && n>=lo && n<=hi);
    return n;
}
int main(void) {
    const int adjacent[5][5]={
      {1,1,0,1,0},{1,1,0,0,1},{0,0,1,1,1},{1,0,1,1,0},{0,1,1,0,1}};
    int n=number(1,100000),m=number(1,10000);
    unsigned char *matrix=malloc((size_t)m*m);
    row *a=calloc(n,sizeof(*a));
    assert(matrix && a);
    for(int i=0;i<m;i++)for(int j=0;j<m;j++) {
        char s;
        assert(scanf(" %c",&s)==1 && (s=='0'||s=='1'));
        matrix[i*m+j]=(s=='1');
        if(j<i)assert(matrix[i*m+j]==matrix[j*m+i]);
    }
    for(int i=0;i<n;i++){
        a[i].block=number(0,4);
        for(int t=0;t<3;t++)a[i].states[t]=number(0,m-1);
        for(int v=0;v<2;v++){
            side *h=&a[i].tags[v];
            for(int t=0;t<2;t++)h->offer[t]=number(-3200,3200);
            for(int t=0;t<3;t++)h->request[t]=number(-192,192);
            assert(!h->offer[1] || h->offer[0]);
            assert(!v || (!h->offer[0] && !h->offer[1]));
        }
    }
    long long counts[2][6]={{0}};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++) {
        const row *x=a+i,*y=a+j;
        if(!adjacent[x->block][y->block])continue;
        int fixed=0;
        for(int k=0;k<3;k++)
            if(!matrix[x->states[k]*m+y->states[k]]) {fixed=1;break;}
        for(int v=0;v<2;v++){
            int q=fixed?0:witness(&x->tags[v],&y->tags[v]);
            if(!fixed && !q){
                fprintf(stderr,"no separating witness for rows %d %d on side %d\n",i,j,v);
                return 1;
            }
            counts[v][q]++;
        }
    }
    for(int v=0;v<2;v++){
        for(int k=0;k<6;k++)printf("%lld%c",counts[v][k],k==5?'\n':' ');
    }
    free(matrix);
    free(a);
    return 0;
}
