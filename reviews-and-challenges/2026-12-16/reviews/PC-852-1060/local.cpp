// Independent upper-bound verifier for Asagiri #1060. Input supplied by local.py.
// Integer inequalities only. No optimization of the candidate bound is used.
#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <array>
using namespace std;
constexpr int D=36, M=1260, L=112271808, WINDOW=20000;
alignas(64) int W[D][M+4], vals[D+1][M+4];
int fee[D], cap[D+1];
uint64_t visited,terminal;
int best;
void extend(const int *cur,int d,int score,bool testcap,int cut){
 ++visited;
 if(score+cap[d]<cut)return;
 if(d==D){
  ++terminal;
  if(testcap || score>L){cerr<<"failed "<<score<<" "<<cut<<endl;exit(2);}
  best=max(best,score);
  return;
 }
 // score = norm-fees. Compute both increments via differences, not packed arithmetic.
 int deltaPlus=0,deltaMinus=0;
 for(int j=0;j<M;++j){
   const int x=cur[j],y=W[d][j];
   deltaPlus+=abs(x+y)-abs(x);deltaMinus+=abs(x-y)-abs(x);
 }
 for(int sign : {-1,1}){
   const int news=score-fee[d]+(sign>0?deltaPlus:deltaMinus);
   if(news+cap[d+1]<cut)continue;
   int *next=vals[d+1];
   for(int j=0;j<M;++j) next[j]=cur[j]+sign*W[d][j];
   extend(next,d+1,news,testcap,cut);
 }
 if(score+cap[d+1]>=cut)extend(cur,d+1,score,testcap,cut);
}
int main(){
 static_assert(sizeof(int)>=4);
 int m;cin>>m;
 for(int d=0;d<D;++d){cin>>fee[d];for(int j=0;j<M;++j)cin>>W[d][j];}
 for(int i=6;i<=D;++i)cin>>cap[i];
 if(!cin || cap[D]!=0)return 2;
 for(int i=D-1;i>=6;--i){
   if(cap[i]<cap[i+1])return 2;
   int val=-fee[i];for(int j=0;j<M;++j)val+=abs(W[i][j]);
   extend(W[i],i+1,val,true,cap[i]+1);
 }
 cout<<"suffix bounds proved, expanded "<<visited<<", rejected violations "<<terminal<<endl;
 visited=terminal=0;
 for(int i=0;i<m;++i){
   fill(vals[6],vals[6]+M,0);
   int val=0;
   for(int j=0;j<6;++j){
      int c;cin>>c;if(!cin||c<-1||c>1)return 2;
      val-=abs(c)*fee[j];
      for(int z=0;z<M;++z)vals[6][z]+=c*W[j][z];
   }
   for(int z=0;z<M;++z)val+=abs(vals[6][z]);
   extend(vals[6],6,val,false,L-WINDOW);
 }
 cout<<"prefix search, expanded "<<visited<<", retained leaves "<<terminal<<endl;
 cout<<"maximum "<<best<<endl;
 if(best!=L)return 2;
}
