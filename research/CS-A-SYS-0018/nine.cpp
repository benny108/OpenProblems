// Bin Huang, assisted by OpenAI Codex. Exact nine-node extension.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
using namespace std;
int w[9],sums[512],pc[512],best[10][153][77];
long long prefixes,profiles,thresholds,tests;
void verify(int b,int d){
    ++thresholds;
    int hit[10]={},tight[10]={};
    for(int mask=1;mask<512;++mask){
        int score=sums[mask&127]+((mask&128)?w[7]:0);
        hit[pc[mask]]+=score>=d;
        tight[pc[mask]]+=score==d;
    }
    for(int r=1;r<9;++r){
        if(tight[r]<8 || r*b>=9*d)continue;
        ++tests;
        if(hit[r]>best[r][b][d]){
            printf("counterexample r=%d d=%d",r,d);
            for(int a:w)printf(" %d",a);
            puts("");exit(1);
        }
    }
}
void visit(int i,int left,int low){
    if(i<7){
        for(int x=low;x*(8-i)<=left;++x){
            w[i]=x;
            visit(i+1,left-x,x);
        }
        return;
    }
    ++prefixes;
    int sum=152-left;
    int count[153]={};
    for(int mask=0;mask<128;++mask){
        if(mask)sums[mask]=sums[mask&(mask-1)]+w[__builtin_ctz(mask)];
        ++count[sums[mask]];
    }
    // All eight tight rows cannot have identical last coordinate.
    // If it is one in all rows, the unique solution is the last unit vector.
    for(int d=low;d<=min(sum,76);++d){
        if(!count[d])continue;
        for(int z=low;z<=min({left,d,76+d-sum});++z){
            if(!count[d-z] || count[d]+count[d-z]<8)continue;
            w[7]=z;
            verify(sum+z,d);
        }
    }
    profiles+=left-low+1;
}
int main(){
    for(int mask=1;mask<512;++mask)pc[mask]=pc[mask>>1]+(mask&1);
    for(int b=8;b<=152;++b)for(int d=1;d<=min(b,76);++d)
        for(int k=1;k<=9;++k){
            int hits[10]={};
            for(int mask=1;mask<512;++mask)
                if(b*pc[mask&((1<<k)-1)]>=k*d)++hits[pc[mask]];
            for(int r=1;r<9;++r)best[r][b][d]=max(best[r][b][d],hits[r]);
        }
    visit(0,152,1);
    printf("prefixes=%lld profiles=%lld thresholds=%lld tests=%lld\n",
           prefixes,profiles,thresholds,tests);
}
