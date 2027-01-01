// Bin Huang, assisted by OpenAI Codex. Direct subset enumeration, n <= 8.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
int n,limit,weights[8],sym[9][77][77],pop[256],sums[256];
long long tested;

void enumerate(int i,int rest,int minval){
    if(i==n){
        if(rest || weights[n-1]==weights[1])return;
        ++tested;
        int hist[9][77]={};
        for(int mask=1;mask<(1<<n);++mask){
            sums[mask]=sums[mask&(mask-1)]+weights[__builtin_ctz(mask)];
            ++hist[pop[mask]][sums[mask]];
        }
        for(int r=1;r<n;++r){
            int tail=0;
            for(int d=limit;d>=weights[n-1];--d){
                tail+=hist[r][d];
                if(tail>sym[r][limit][d]){puts("counterexample");exit(1);}
            }
        }
        return;
    }
    for(int x=minval;x*(n-i)<=rest;++x){
        weights[i]=x;
        enumerate(i+1,rest-x,x);
    }
}
int main(){
    for(int mask=0;mask<256;++mask)pop[mask]=__builtin_popcount(mask);
    for(n=2;n<=8;++n){
        for(limit=1;limit<=76;++limit){
            for(int k=1;k<=n;++k){
                int counts[9][77]={};
                for(int mask=1;mask<(1<<n);++mask)
                    ++counts[pop[mask]][limit*pop[mask&((1<<k)-1)]/k];
                for(int r=1;r<n;++r){
                    int hits=0;
                    for(int d=limit;d>=1;--d){
                        hits+=counts[r][d];
                        sym[r][limit][d]=max(sym[r][limit][d],hits);
                    }
                }
            }
            enumerate(1,limit,0);
        }
    }
    printf("profiles with an empty node checked: %lld\n",tested);
}
