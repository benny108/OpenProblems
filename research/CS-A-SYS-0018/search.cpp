// Bin Huang, assisted by OpenAI Codex. Exact bounded integer partition search.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U = unsigned long long;
constexpr int N=41, B=77;
U binom[N][N], ways[N][B], best[N][B];
int n,b,maxSupport;
vector<int> parts;
long long tested;

void visit(int left,int limit){
    int m=parts.size();
    if(left){
        if(m==maxSupport || left>(n-m)*limit)return;
        for(int x=min(limit,left);x>=1;--x){
            parts.push_back(x);
            for(int r=m+1;r>=1;--r)
                for(int j=b-left+x;j>=x;--j)ways[r][j]+=ways[r-1][j-x];
            visit(left-x,x);
            for(int r=1;r<=m+1;++r)
                for(int j=b-left+x;j>=x;--j)ways[r][j]-=ways[r-1][j-x];
            parts.pop_back();
        }
        return;
    }
    if(parts.front()==parts.back())return;
    ++tested;
    for(int r=1;r<n;++r){
        U tail=0;
        for(int d=b;d>=parts.front() && n*d>r*b;--d){
            for(int a=max(1,r-n+m);a<=min(m,r);++a)
                tail+=ways[a][d]*binom[n-m][r-a];
            if(tail>best[r][d]){
                printf("n=%d r=%d b=%d d=%d hits=%llu symmetric=%llu weights:",n,r,b,d,tail,best[r][d]);
                for(int x:parts)printf(" %d",x);
                puts("");exit(0);
            }
        }
    }
}
int main(int argc,char**argv){
    if(argc!=3 && argc!=4)return 2;
    int cap=atoi(argv[1]),total=atoi(argv[2]);
    if(cap<2||cap>=N||total<1||total>=B)return 2;
    for(int i=0;i<=cap;++i){
        binom[i][0]=1;
        for(int j=1;j<=i;++j)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];
    }
    ways[0][0]=1;
    for(b=1;b<=total;++b){
        for(n=(argc==4?cap:2);n<=cap;++n){
            maxSupport=argc==4?atoi(argv[3]):n;
            if(maxSupport<1||maxSupport>n)return 2;
            for(int r=1;r<n;++r)for(int d=1;d<=b;++d){
                U top=0;
                for(int k=1;k<=n;++k){
                    U hits=0;
                    for(int j=(k*d+b-1)/b;j<=min(k,r);++j)
                        hits+=binom[k][j]*binom[n-k][r-j];
                    top=max(top,hits);
                }
                best[r][d]=top;
            }
            visit(b,b);
        }
        printf("total=%d cumulative=%lld\n",b,tested);fflush(stdout);
    }
}
