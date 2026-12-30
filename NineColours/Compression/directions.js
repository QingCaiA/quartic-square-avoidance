"use strict";
// Solve a batch of difficult direction words. All masks are signed 32-bit.
// Groups are components of selected equalities, maintained by rollback.
const fs=require("fs");
const masks=n=>new Int32Array(n);
const vertex=masks(64), parent=masks(64), pin=masks(64), cnt=masks(64), apart=masks(32),
      extra=masks(32),fixed=masks(64), avail=masks(64), ends=masks(64);
function bit(v){return 1<<v}
function index(x){return 31-Math.clz32(x)}
function root(i){while(parent[i]!=i)i=parent[i];return i}
function solve([E,Tnum,P,L,limit],tight){
  let N=E.length, start=N-Tnum;
  apart.fill(0);for(let [x,y] of L){apart[x]|=bit(y);apart[y]|=bit(x)}
  extra.fill(4);
  for(let i=0;i<N;i++){
    let [u,v,f]=E[i];let m=bit(u)|bit(v);
    parent[i]=i;vertex[i]=m;pin[i]=f?m:0;cnt[i]=1;
    if(u<16&&v>=16)--extra[v];
  }
  function budget(){
    let k=0,old=0;
    for(let i=0;i<N;i++)if(parent[i]===i){
      if(pin[i])fixed[old++]=i;
      else if(cnt[i]>1)ends[k++]=vertex[i]
    }
    for(let i=0;i<k;i++){
      let s=ends[i],cost=0;
      for(let j=0;j<old;j++){
        let a=fixed[j],p=pin[a];
        if((p&65535)?(vertex[a]&s):(vertex[a]&s&65535))++cost;
      }
      let os=s&~65535;
      while(os){
        let zb=os&-os,z=index(zb),n=extra[z];os^=zb;
        for(let j=start;j<N;j++){
          let t=bit(E[j][0])|bit(E[j][1]);
          if((t&zb) && (t&s)===t){
             --n;
             if(z===E[j][0]&&!(vertex[root(j)]&s&65535))++cost;
          }
        }
        if(tight){let seen=0;
        for(let j=start;j<N;j++){
          let t=bit(E[j][0])|bit(E[j][1]);
          if((t&zb) && (t&s)===t)seen|=t&~zb;
        }
        for(let j=start;j<N;j++){
          let t=bit(E[j][0])|bit(E[j][1]);
          if((t&zb) && (t&s)!==t && (vertex[root(j)]&s&65535)){
            let y=t&~zb;
            if(!(seen&~apart[index(y)])){seen|=y;--n}
          }
        }
        }
        if(n>0)cost+=n;
      }
      if(cost>limit)return false;
      avail[i]=cost;
    }
    while(k){
      let i=0;
      for(;i<k;i++){
        let cost=avail[i]-1;
        for(let j=0;j<k;j++)if(ends[i]&ends[j])++cost;
        if(cost<=limit)break;
      }
      if(i==k)return false;
      --k;avail[i]=avail[k];ends[i]=ends[k];
    }
    return true;
  }
  function go(h,word){
    if(h==P.length)return budget()?word:-1;
    let o=P[h];
    pick: for(let bi=0;bi<2;bi++){
      let b=bi^o[4],u=root(o[b]),v=root(o[b+2]);
      if(u===v){
        let good=go(h+1,word*2+b);if(good>=0)return good;
        continue;
      }
      let a=vertex[u],d=vertex[v],p=pin[u],q=pin[v],s=a|d,r=p|q;
      if((a&d)||(p&&q)||(p&&(d&~65535))||(q&&(a&~65535)))continue;
      if(r){
        for(let j=0;j<N;j++){
          if(parent[j]!==j || j===u || j===v || !(vertex[j]&s&65535))continue;
          let w=pin[j];if(!w)continue;
          if(!(r&w)||(!(65535&(r|w))&&!(apart[index(r&~w)]&(w&~r))))continue pick;
        }
      }else{
        let os=a&~65535;
        while(os){let x=os&-os;os^=x;if((d&~65535)&~apart[index(x)])continue pick;}
      }
      parent[v]=u;vertex[u]=s;pin[u]=r;cnt[u]+=cnt[v];
      let result=go(h+1,word*2+b);
      parent[v]=v;vertex[u]=a;pin[u]=p;cnt[u]-=cnt[v];
      if(result>=0)return result;
    }
    return -1;
  }
  return go(0,0);
}
const problems=JSON.parse(fs.readFileSync(0,'utf8'));
const results=problems.map(p=>{
  const a=solve(p,false);
  return a<0?solve(p,true):a;
});
process.stdout.write(JSON.stringify(results));
