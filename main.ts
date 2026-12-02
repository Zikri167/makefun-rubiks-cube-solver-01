// Rubik's Cube two-phase solver (Kociemba), original implementation.
// Deterministic: all search budgets count expanded nodes, never wall time.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// ---------- cubie geometry derived from 3D coordinates ----------
const CPOS = [[1,1,1],[-1,1,1],[-1,1,-1],[1,1,-1],[1,-1,1],[-1,-1,1],[-1,-1,-1],[1,-1,-1]];
const EPOS = [[1,1,0],[0,1,1],[-1,1,0],[0,1,-1],[1,-1,0],[0,-1,1],[-1,-1,0],[0,-1,-1],[1,0,1],[-1,0,1],[-1,0,-1],[1,0,-1]];
const key3 = (a) => (a[0]+1)*9+(a[1]+1)*3+(a[2]+1);
const cIdx = new Map(CPOS.map((p,i)=>[key3(p),i]));
const eIdx = new Map(EPOS.map((p,i)=>[key3(p),i]));
const ROT = [
  (p)=>[-p[2],p[1],p[0]], (p)=>[p[0],p[2],-p[1]], (p)=>[p[1],-p[0],p[2]],
  (p)=>[p[2],p[1],-p[0]], (p)=>[p[0],-p[2],p[1]], (p)=>[-p[1],p[0],p[2]],
];
const LAYER = [(p)=>p[1]===1,(p)=>p[0]===1,(p)=>p[2]===1,(p)=>p[1]===-1,(p)=>p[0]===-1,(p)=>p[2]===-1];
const cDirs = (p)=> (p[0]*p[1]*p[2]>0) ? [[0,p[1],0],[0,0,p[2]],[p[0],0,0]] : [[0,p[1],0],[p[0],0,0],[0,0,p[2]]];
const eDirs = (p)=>{ const d=[]; if(p[0]!==0)d.push([p[0],0,0]); if(p[1]!==0)d.push([0,p[1],0]); if(p[2]!==0)d.push([0,0,p[2]]); return d; };
const ePrimaryFace = (p)=> p[1]!==0 ? [0,p[1],0] : [0,0,p[2]];
const dirEq = (a,b)=>a[0]===b[0]&&a[1]===b[1]&&a[2]===b[2];
const MOVES=[];
for (let f=0; f<6; f++) {
  const cpFrom=new Int32Array(8), coDelta=new Int32Array(8), epFrom=new Int32Array(12), eoDelta=new Int32Array(12);
  for (let i=0;i<8;i++){ cpFrom[i]=i; }
  for (let i=0;i<12;i++){ epFrom[i]=i; }
  for (let i=0;i<8;i++){ const p=CPOS[i]; if(!LAYER[f](p)) continue;
    const q=ROT[f](p); const to=cIdx.get(key3(q)); cpFrom[to]=i;
    const v=ROT[f](cDirs(p)[0]); coDelta[to]=cDirs(q).findIndex(d=>dirEq(d,v));
  }
  for (let i=0;i<12;i++){ const p=EPOS[i]; if(!LAYER[f](p)) continue;
    const q=ROT[f](p); const to=eIdx.get(key3(q)); epFrom[to]=i;
    eoDelta[to]= dirEq(ROT[f](ePrimaryFace(p)), ePrimaryFace(q)) ? 0 : 1;
  }
  // powers
  let ccp=Int32Array.from([0,1,2,3,4,5,6,7]), cco=new Int32Array(8), cep=Int32Array.from([0,1,2,3,4,5,6,7,8,9,10,11]), ceo=new Int32Array(12);
  for (let pw=0;pw<3;pw++){
    const ncp=new Int32Array(8),nco=new Int32Array(8),nep=new Int32Array(12),neo=new Int32Array(12);
    for(let to=0;to<8;to++){ const fr=cpFrom[to]; ncp[to]=ccp[fr]; nco[to]=(cco[fr]+coDelta[to])%3; }
    for(let to=0;to<12;to++){ const fr=epFrom[to]; nep[to]=cep[fr]; neo[to]=(ceo[fr]+eoDelta[to])%2; }
    ccp=ncp;cco=nco;cep=nep;ceo=neo;
    MOVES.push({cpFrom:Int32Array.from(ccp),coDelta:Int32Array.from(cco),epFrom:Int32Array.from(cep),eoDelta:Int32Array.from(ceo)});
  }
}
function applyMove(st,m){
  const mv=MOVES[m]; const cp=new Int32Array(8),co=new Int32Array(8),ep=new Int32Array(12),eo=new Int32Array(12);
  for(let to=0;to<8;to++){const fr=mv.cpFrom[to]; cp[to]=st.cp[fr]; co[to]=(st.co[fr]+mv.coDelta[to])%3;}
  for(let to=0;to<12;to++){const fr=mv.epFrom[to]; ep[to]=st.ep[fr]; eo[to]=(st.eo[fr]+mv.eoDelta[to])%2;}
  return {cp,co,ep,eo};
}
function applySeq(st,seq){ let s=st; for(const m of seq) s=applyMove(s,m); return s; }
function solvedState(){ return {cp:Int32Array.from([0,1,2,3,4,5,6,7]),co:new Int32Array(8),ep:Int32Array.from([0,1,2,3,4,5,6,7,8,9,10,11]),eo:new Int32Array(12)}; }
function isSolved(st){ for(let i=0;i<8;i++) if(st.cp[i]!==i||st.co[i]!==0) return false; for(let i=0;i<12;i++) if(st.ep[i]!==i||st.eo[i]!==0) return false; return true; }
function invertState(st){
  const cp=new Int32Array(8),co=new Int32Array(8),ep=new Int32Array(12),eo=new Int32Array(12);
  for(let i=0;i<8;i++) cp[st.cp[i]]=i;
  for(let to=0;to<8;to++) co[to]=(3-st.co[cp[to]])%3;
  for(let i=0;i<12;i++) ep[st.ep[i]]=i;
  for(let to=0;to<12;to++) eo[to]=st.eo[ep[to]];
  return {cp,co,ep,eo};
}
function composeState(T,st){
  const cp=new Int32Array(8),co=new Int32Array(8),ep=new Int32Array(12),eo=new Int32Array(12);
  for(let to=0;to<8;to++){ cp[to]=st.cp[T.cp[to]]; co[to]=(st.co[T.cp[to]]+T.co[to])%3; }
  for(let to=0;to<12;to++){ ep[to]=st.ep[T.ep[to]]; eo[to]=(st.eo[T.ep[to]]+T.eo[to])%2; }
  return {cp,co,ep,eo};
}
const invMove=(m)=>{ const f=(m/3)|0,p=m%3; return f*3+(p===1?1:(p===0?2:0)); };
const moveName=(m)=>FACES[(m/3)|0]+['','2',"'"][m%3];
// ---------- facelet <-> cubie ----------
function faceletIndex(face,pos){
  const [x,y,z]=pos;
  switch(face){
    case 0: return (z+1)*3+(x+1); case 3: return (1-z)*3+(x+1);
    case 1: return (1-y)*3+(1-z); case 4: return (1-y)*3+(z+1);
    case 2: return (1-y)*3+(x+1); case 5: return (1-y)*3+(1-x);
  }
}
const dirFace=(d)=> d[1]===1?0 : d[1]===-1?3 : d[0]===1?1 : d[0]===-1?4 : d[2]===1?2 : 5;
const FACELETS=[];
for(let f=0;f<6;f++) for(let n=0;n<9;n++){
  const r=(n/3)|0,c=n%3; let pos;
  if(f===0) pos=[c-1,1,r-1]; else if(f===3) pos=[c-1,-1,1-r];
  else if(f===1) pos=[1,1-r,1-c]; else if(f===4) pos=[-1,1-r,c-1];
  else if(f===2) pos=[c-1,1-r,1]; else pos=[1-c,1-r,-1];
  FACELETS.push({pos,normal:[[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]][f]});
}
function fromFacelets(s){
  const st=solvedState();
  const cornerHomeColors=CPOS.map(p=>cDirs(p).map(d=>FACES[dirFace(d)]).sort().join(''));
  const edgeHomeColors=EPOS.map(p=>eDirs(p).map(d=>FACES[dirFace(d)]).sort().join(''));
  for(let i=0;i<8;i++){
    const p=CPOS[i];
    const cols=cDirs(p).map(d=>{ const f=dirFace(d); return s[f*9+faceletIndex(f,p)]; });
    st.cp[i]=cornerHomeColors.indexOf(cols.slice().sort().join(''));
    st.co[i]=cols.findIndex(c=>c==='U'||c==='D');
  }
  for(let i=0;i<12;i++){
    const p=EPOS[i]; const ds=eDirs(p);
    const cols=ds.map(d=>{ const f=dirFace(d); return s[f*9+faceletIndex(f,p)]; });
    st.ep[i]=edgeHomeColors.indexOf(cols.slice().sort().join(''));
    let pi=cols.findIndex(c=>c==='U'||c==='D');
    if(pi<0) pi=cols.findIndex(c=>c==='F'||c==='B');
    st.eo[i]= dirEq(ds[pi], ePrimaryFace(p)) ? 0 : 1;
  }
  return st;
}
function conjugateFacelets(s,R){
  const out=new Array(54);
  const relabel=(ch)=>{ const f=FACES.indexOf(ch); return FACES[dirFace(R([[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]][f]))]; };
  for(let i=0;i<54;i++){
    const {pos,normal}=FACELETS[i];
    const p2=R(pos), f2=dirFace(R(normal));
    out[f2*9+faceletIndex(f2,p2)]=relabel(s[i]);
  }
  return out.join('');
}
const RX=(p)=>[p[0],-p[2],p[1]], RZ=(p)=>[-p[1],p[0],p[2]];
const RXi=(p)=>[p[0],p[2],-p[1]], RZi=(p)=>[p[1],-p[0],p[2]];
function mapMoveBack(m,Rinv){
  const f=(m/3)|0,p=m%3;
  return dirFace(Rinv([[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]][f]))*3+p;
}
// ---------- coordinates & move tables ----------
const FACT=[1,1,2,6,24,120,720,5040,40320];
function permRankArr(p,n){ let r=0; for(let i=0;i<n;i++){ let c=0; for(let j=i+1;j<n;j++) if(p[j]<p[i]) c++; r+=c*FACT[n-1-i]; } return r; }
function permUnrank(r,n){ const p=new Int32Array(n); const used=new Array(n).fill(false); for(let i=0;i<n;i++){ const f=FACT[n-1-i]; let k=(r/f)|0; r%=f; let j=-1; for(let t=0;t<n;t++){ if(!used[t]){ k--; if(k<0){j=t;break;} } } p[i]=j; used[j]=true; } return p; }
const BINOM=[]; for(let n=0;n<13;n++){ BINOM.push(new Int32Array(13)); for(let k=0;k<13;k++) BINOM[n][k]=(k===0||k===n)?1:(k>n?0:BINOM[n-1][k-1]+BINOM[n-1][k]); }
function twistOf(co){ let t=0; for(let i=6;i>=0;i--) t=t*3+co[i]; return t; }
function flipOf(eo){ let t=0; for(let i=10;i>=0;i--) t=t*2+eo[i]; return t; }
function sliceOf(ep){ let r=0,k=0; for(let i=0;i<12;i++) if(ep[i]>=8){ k++; r+=BINOM[i][k]; } return r; }
const SLICE_GOAL=494;
const twistMove=new Uint16Array(2187*18), flipMove=new Uint16Array(2048*18), sliceMove=new Uint16Array(495*18);
{ // twist
  const co=new Int32Array(8);
  for(let t=0;t<2187;t++){ let x=t,s=0; for(let i=0;i<7;i++){ co[i]=x%3; s+=co[i]; x=(x/3)|0; } co[7]=(3-(s%3))%3;
    for(let m=0;m<18;m++){ const mv=MOVES[m]; let nt=0; for(let i=6;i>=0;i--) nt=nt*3+((co[mv.cpFrom[i]]+mv.coDelta[i])%3); twistMove[t*18+m]=nt; } }
}
{ // flip
  const eo=new Int32Array(12);
  for(let t=0;t<2048;t++){ let x=t,s=0; for(let i=0;i<11;i++){ eo[i]=x%2; s+=eo[i]; x=(x/2)|0; } eo[11]=s%2;
    for(let m=0;m<18;m++){ const mv=MOVES[m]; let nt=0; for(let i=10;i>=0;i--) nt=nt*2+((eo[mv.epFrom[i]]+mv.eoDelta[i])%2); flipMove[t*18+m]=nt; } }
}
{ // slice via masks
  const maskToRank=new Int32Array(4096).fill(-1); const rankToMask=new Int32Array(495);
  for(let mask=0;mask<4096;mask++){ let bits=0; for(let i=0;i<12;i++) if(mask>>i&1) bits++; if(bits!==4) continue;
    let r=0,k=0; for(let i=0;i<12;i++) if(mask>>i&1){ k++; r+=BINOM[i][k]; } maskToRank[mask]=r; rankToMask[r]=mask; }
  for(let t=0;t<495;t++){ const mask=rankToMask[t];
    for(let m=0;m<18;m++){ const mv=MOVES[m]; let nm=0; for(let to=0;to<12;to++) if(mask>>mv.epFrom[to]&1) nm|=1<<to; sliceMove[t*18+m]=maskToRank[nm]; } }
}
const P2MOVES=[0,1,2,9,10,11,4,13,7,16];
function cpOf(st){ return permRankArr(st.cp,8); }
function ep8Of(st){ let r=0; for(let i=0;i<8;i++){ let c=0; for(let j=i+1;j<8;j++) if(st.ep[j]<st.ep[i]) c++; r+=c*FACT[7-i]; } return r; }
function spOf(st){ let r=0; for(let i=0;i<4;i++){ let c=0; for(let j=i+1;j<4;j++) if(st.ep[8+j]<st.ep[8+i]) c++; r+=c*FACT[3-i]; } return r; }
const cpMove=new Uint32Array(40320*10), epMove=new Uint32Array(40320*10), spMove=new Uint16Array(24*10);
{
  const perms8=[]; for(let t=0;t<40320;t++) perms8.push(permUnrank(t,8));
  const np=new Int32Array(8);
  for(let t=0;t<40320;t++){ const p=perms8[t];
    for(let i=0;i<10;i++){ const mv=MOVES[P2MOVES[i]]; for(let to=0;to<8;to++) np[to]=p[mv.cpFrom[to]]; cpMove[t*10+i]=permRankArr(np,8); }
    for(let i=0;i<10;i++){ const mv=MOVES[P2MOVES[i]]; for(let to=0;to<8;to++) np[to]=p[mv.epFrom[to]]; epMove[t*10+i]=permRankArr(np,8); }
  }
  const np4=new Int32Array(4);
  for(let t=0;t<24;t++){ const p=permUnrank(t,4);
    for(let i=0;i<10;i++){ const mv=MOVES[P2MOVES[i]]; for(let to=0;to<4;to++) np4[to]=p[mv.epFrom[8+to]-8]; spMove[t*10+i]=permRankArr(np4,4); }
  }
}
function bfsPair(nA,nB,tabA,strideA,tabB,strideB,goalA,goalB,nMoves){
  const tab=new Uint8Array(nA*nB).fill(255);
  const q=new Int32Array(nA*nB); let qh=0,qt=0;
  tab[goalA*nB+goalB]=0; q[qt++]=goalA*nB+goalB;
  while(qh<qt){ const cur=q[qh++]; const a=(cur/nB)|0,b=cur%nB; const d=tab[cur]+1;
    const aOff=a*strideA, bOff=b*strideB;
    for(let mi=0;mi<nMoves;mi++){ const idx=tabA[aOff+mi]*nB+tabB[bOff+mi]; if(tab[idx]===255){ tab[idx]=d; q[qt++]=idx; } }
  }
  return tab;
}
const pruneTS=bfsPair(2187,495,twistMove,18,sliceMove,18,0,SLICE_GOAL,18);
const pruneFS=bfsPair(2048,495,flipMove,18,sliceMove,18,0,SLICE_GOAL,18);
const pruneTF=bfsPair(2187,2048,twistMove,18,flipMove,18,0,0,18);
const pruneCS=bfsPair(40320,24,cpMove,10,spMove,10,0,0,10);
const pruneES=bfsPair(40320,24,epMove,10,spMove,10,0,0,10);
function h1(tw,fl,sl){ const a=pruneTS[tw*495+sl], b=pruneFS[fl*495+sl], c=pruneTF[tw*2048+fl]; return a>b?(a>c?a:c):(b>c?b:c); }
function h2(cp,ep,sp){ const a=pruneCS[cp*24+sp], b=pruneES[ep*24+sp]; return a>b?a:b; }
// fused child-heuristic tables: U1[(tw*495+sl)*18+m]=TS of child, U2[(fl*495+sl)*18+m]=FS of child, U3[(tw*2048+fl)*18+m]=TF of child
const U1=new Uint8Array(2187*495*18), U2=new Uint8Array(2048*495*18), U3=new Uint8Array(2187*2048*18);
for(let tw=0;tw<2187;tw++) for(let sl=0;sl<495;sl++){ const base=(tw*495+sl)*18; for(let m=0;m<18;m++) U1[base+m]=pruneTS[twistMove[tw*18+m]*495+sliceMove[sl*18+m]]; }
for(let fl=0;fl<2048;fl++) for(let sl=0;sl<495;sl++){ const base=(fl*495+sl)*18; for(let m=0;m<18;m++) U2[base+m]=pruneFS[flipMove[fl*18+m]*495+sliceMove[sl*18+m]]; }
for(let tw=0;tw<2187;tw++) for(let fl=0;fl<2048;fl++){ const base=(tw*2048+fl)*18; for(let m=0;m<18;m++) U3[base+m]=pruneTF[twistMove[tw*18+m]*2048+flipMove[fl*18+m]]; }
// corner-perm move table under all 18 moves + BFS distance (admissible bound on remaining total moves)
const cpMove18=new Uint32Array(40320*18);
{
  const np=new Int32Array(8);
  for(let t=0;t<40320;t++){ const p=permUnrank(t,8);
    for(let m=0;m<18;m++){ const mv=MOVES[m]; for(let to=0;to<8;to++) np[to]=p[mv.cpFrom[to]]; cpMove18[t*18+m]=permRankArr(np,8); }
  }
}
const cornerDist=new Uint8Array(40320).fill(255);
{ const q=new Int32Array(40320); let qh=0,qt=0; cornerDist[0]=0; q[qt++]=0;
  while(qh<qt){ const cur=q[qh++]; const d=cornerDist[cur]+1; for(let m=0;m<18;m++){ const nx=cpMove18[cur*18+m]; if(cornerDist[nx]===255){ cornerDist[nx]=d; q[qt++]=nx; } } } }
// phase-2 corner-only distance (for ordering streaming candidates)
const cornerP2Dist=new Uint8Array(40320).fill(255);
{ const q=new Int32Array(40320); let qh=0,qt=0; cornerP2Dist[0]=0; q[qt++]=0;
  while(qh<qt){ const cur=q[qh++]; const d=cornerP2Dist[cur]+1; for(let i=0;i<10;i++){ const nx=cpMove[cur*10+i]; if(cornerP2Dist[nx]===255){ cornerP2Dist[nx]=d; q[qt++]=nx; } } } }
// ---------- search ----------
const faceOf=(m)=>(m/3)|0;
function mergeSeq(seq){
  const out=[];
  for(const m of seq){
    if(out.length && faceOf(out[out.length-1])===faceOf(m)){
      const r=(((out[out.length-1]%3)+1)+((m%3)+1))%4;
      out.pop(); if(r!==0) out.push(faceOf(m)*3+(r-1));
    } else out.push(m);
  }
  return out;
}
// reusable DFS buffers
const MAXD=32;
const bufM=new Int32Array(MAXD*18), bufH=new Int32Array(MAXD*18), bufA=new Int32Array(MAXD*18), bufB=new Int32Array(MAXD*18), bufC=new Int32Array(MAXD*18), bufD=new Int32Array(MAXD*18), bufE=new Int32Array(MAXD*18), bufF=new Int32Array(MAXD*18), bufOrd=new Int32Array(MAXD*18);
const cntH=new Int32Array(256);
function sortBuf(depth,n){
  const off=depth*18;
  let mx=0;
  for(let k=0;k<n;k++){ const h=bufH[off+k]; cntH[h]++; if(h>mx) mx=h; }
  let sum=0; for(let i=0;i<=mx;i++){ const c=cntH[i]; cntH[i]=sum; sum+=c; }
  for(let k=0;k<n;k++) bufOrd[off+cntH[bufH[off+k]]++]=k;
  for(let i=0;i<=mx;i++) cntH[i]=0;
}
// allowed move lists per lastFace (index lastFace+1), precomputed
const P1ALLOW=[]; for(let lf=-1;lf<6;lf++){ const arr=[]; for(let m=0;m<18;m++){ const f=faceOf(m); if(f===lf) continue; if(lf>=0&&(f%3)===(lf%3)&&f<lf) continue; arr.push(m); } P1ALLOW.push(arr); }
const P2ALLOW=[]; for(let lf=-1;lf<6;lf++){ const arr=[]; for(let i=0;i<10;i++){ const f=faceOf(P2MOVES[i]); if(f===lf) continue; if(lf>=0&&(f%3)===(lf%3)&&f<lf) continue; arr.push(i); } P2ALLOW.push(arr); }
// phase-2 pattern database: (corner cubies 0-2 positions) x (edge cubies 0-2 positions) x slice perm
function triplePosRank(p0,p1,p2){ const q1=p1-(p1>p0?1:0), q2=p2-(p2>p0?1:0)-(p2>p1?1:0); return p0*42+q1*6+q2; }
function triplePosUnrank(r){ const p0=(r/42)|0; r%=42; const q1=(r/6)|0, q2=r%6; const p1=q1+(q1>=p0?1:0); let p2=q2; const e0=Math.min(p0,p1),e1=Math.max(p0,p1); if(p2>=e0)p2++; if(p2>=e1)p2++; return [p0,p1,p2]; }
const cposMove=new Uint16Array(336*10), eposMove=new Uint16Array(336*10);
{
  for(let i=0;i<10;i++){ const mv=MOVES[P2MOVES[i]];
    const cinv=new Int32Array(8), einf=new Int32Array(12);
    for(let to=0;to<8;to++) cinv[mv.cpFrom[to]]=to;
    for(let to=0;to<12;to++) einf[mv.epFrom[to]]=to;
    for(let r=0;r<336;r++){ const [p0,p1,p2]=triplePosUnrank(r);
      cposMove[r*10+i]=triplePosRank(cinv[p0],cinv[p1],cinv[p2]);
      eposMove[r*10+i]=triplePosRank(einf[p0],einf[p1],einf[p2]);
    }
  }
}
const pdbP2=new Uint8Array(336*336*24).fill(255);
{ const q=new Int32Array(336*336*24); let qh=0,qt=0; pdbP2[0]=0; q[qt++]=0;
  while(qh<qt){ const cur=q[qh++]; const sp=cur%24; const tmp=(cur/24)|0; const ep=tmp%336, cp=(tmp/336)|0; const d=pdbP2[cur]+1;
    for(let i=0;i<10;i++){ const nidx=(cposMove[cp*10+i]*336+eposMove[ep*10+i])*24+spMove[sp*10+i]; if(pdbP2[nidx]===255){ pdbP2[nidx]=d; q[qt++]=nidx; } }
  } }
function p2PatternCoords(st){
  const cp3=[0,0,0], ep3=[0,0,0];
  for(let k=0;k<3;k++){ for(let i=0;i<8;i++){ if(st.cp[i]===k) cp3[k]=i; if(st.ep[i]===k) ep3[k]=i; } }
  return [triplePosRank(cp3[0],cp3[1],cp3[2]), triplePosRank(ep3[0],ep3[1],ep3[2])];
}
function h2x(cp,ep,sp,cpos,epos){
  let h=pruneCS[cp*24+sp]; const b=pruneES[ep*24+sp]; if(b>h)h=b;
  const p=pdbP2[(cpos*336+epos)*24+sp]; if(p>h)h=p;
  return h;
}
// dedicated phase-2 DFS buffers (must not alias phase-1 buffers: phase2 runs inside phase-1 streaming)
const p2M=new Int32Array(MAXD*18), p2H=new Int32Array(MAXD*18), p2A=new Int32Array(MAXD*18), p2B=new Int32Array(MAXD*18), p2C=new Int32Array(MAXD*18), p2G=new Int32Array(MAXD*18), p2H3=new Int32Array(MAXD*18);
function phase2Solve(cp,ep,sp,cpos,epos,bound,nodeCap,counter){
  const path=new Int32Array(MAXD);
  const lb=h2x(cp,ep,sp,cpos,epos);
  for(let limit=lb; limit<=bound; limit++){
    let found=false;
    const dfs=(c,e,s,cp3,ep3,depth,lastFace)=>{
      if(found) return;
      counter.n++; if(counter.n>nodeCap) return;
      if(depth===limit){ if(c===0&&e===0&&s===0) found=true; return; }
      const rem=limit-depth, off=depth*18; let n=0;
      const allow=P2ALLOW[lastFace+1];
      for(let ai=0;ai<allow.length;ai++){
        const i=allow[ai];
        const nc=cpMove[c*10+i], ne=epMove[e*10+i], ns=spMove[s*10+i];
        const ncp3=cposMove[cp3*10+i], nep3=eposMove[ep3*10+i];
        const hh=h2x(nc,ne,ns,ncp3,nep3);
        if(hh>rem-1) continue;
        p2M[off+n]=P2MOVES[i]; p2H[off+n]=hh; p2A[off+n]=nc; p2B[off+n]=ne; p2C[off+n]=ns; p2G[off+n]=ncp3; p2H3[off+n]=nep3; n++;
      }
      for(let i2=1;i2<n;i2++){ const h=p2H[off+i2],m=p2M[off+i2],a2=p2A[off+i2],b2=p2B[off+i2],c2=p2C[off+i2],g2=p2G[off+i2],h3=p2H3[off+i2]; let j=i2-1;
        while(j>=0&&p2H[off+j]>h){ p2H[off+j+1]=p2H[off+j]; p2M[off+j+1]=p2M[off+j]; p2A[off+j+1]=p2A[off+j]; p2B[off+j+1]=p2B[off+j]; p2C[off+j+1]=p2C[off+j]; p2G[off+j+1]=p2G[off+j]; p2H3[off+j+1]=p2H3[off+j]; j--; }
        p2H[off+j+1]=h; p2M[off+j+1]=m; p2A[off+j+1]=a2; p2B[off+j+1]=b2; p2C[off+j+1]=c2; p2G[off+j+1]=g2; p2H3[off+j+1]=h3; }
      for(let k=0;k<n;k++){
        path[depth]=p2M[off+k];
        dfs(p2A[off+k],p2B[off+k],p2C[off+k],p2G[off+k],p2H3[off+k],depth+1,faceOf(p2M[off+k]));
        if(found||counter.n>nodeCap) return;
      }
    };
    dfs(cp,ep,sp,cpos,epos,0,-1);
    if(found) return Array.from(path.slice(0,limit));
    if(counter.n>nodeCap) return null;
  }
  return null;
}
// candidate phase-2 coords from tracked cp rank + ep-only application of p1path
const permTable8=new Int32Array(40320*8);
for(let t=0;t<40320;t++){ const p=permUnrank(t,8); for(let i=0;i<8;i++) permTable8[t*8+i]=p[i]; }
const epA=new Int32Array(12), epB=new Int32Array(12);
function candidateCoords2(st0,p1path,d1,cpRank){
  let cur=epA, nxt=epB;
  for(let i=0;i<12;i++) cur[i]=st0.ep[i];
  for(let s2=0;s2<d1;s2++){
    const mv=MOVES[p1path[s2]];
    for(let to=0;to<12;to++) nxt[to]=cur[mv.epFrom[to]];
    const t=cur; cur=nxt; nxt=t;
  }
  let ep=0; for(let i=0;i<8;i++){ let c=0; for(let j=i+1;j<8;j++) if(cur[j]<cur[i]) c++; ep+=c*FACT[7-i]; }
  let sp=0; for(let i=0;i<4;i++){ let c=0; for(let j=i+1;j<4;j++) if(cur[8+j]<cur[8+i]) c++; sp+=c*FACT[3-i]; }
  const cp3=[0,0,0], ep3=[0,0,0];
  const po=cpRank*8;
  for(let k=0;k<3;k++){ for(let i=0;i<8;i++){ if(permTable8[po+i]===k) cp3[k]=i; if(cur[i]===k) ep3[k]=i; } }
  return [ep,sp,triplePosRank(cp3[0],cp3[1],cp3[2]),triplePosRank(ep3[0],ep3[1],ep3[2])];
}

// Bounded DFS phase-2 with transposition table: find any solution with length <= bound.
const TT_SIZE=1<<21, TT_MASK=TT_SIZE-1;
const ttGen=new Int32Array(TT_SIZE), ttKeyA=new Int32Array(TT_SIZE), ttKeyB=new Int32Array(TT_SIZE), ttVal=new Int32Array(TT_SIZE);
let ttCurGen=0;
function phase2FindTT(cp,ep,sp,cpos,epos,bound,nodeCap,counter){
  const path=new Int32Array(MAXD);
  const gen=++ttCurGen;
  let foundLen=-1;
  const dfs=(c,e,s,cp3,ep3,depth,lastFace)=>{
    if(foundLen>=0) return;
    counter.n++; if(counter.n>nodeCap) return;
    if(c===0&&e===0&&s===0){ foundLen=depth; return; }
    const rem=bound-depth;
    if(rem===0) return;
    const keyA=c*40320+e, keyB=s*7+(lastFace+1);
    let hidx=((keyA*2654435761)>>>0 ^ (keyB*40503)) & TT_MASK;
    let prev=-1;
    for(let pr=0;pr<8;pr++){
      const idx=(hidx+pr)&TT_MASK;
      if(ttGen[idx]!==gen) break;
      if(ttKeyA[idx]===keyA&&ttKeyB[idx]===keyB){ prev=ttVal[idx]; break; }
    }
    if(prev>=rem) return;
    const off=depth*18; let n=0;
    const allow=P2ALLOW[lastFace+1];
    for(let ai=0;ai<allow.length;ai++){
      const i=allow[ai];
      const nc=cpMove[c*10+i], ne=epMove[e*10+i], ns=spMove[s*10+i];
      const ncp3=cposMove[cp3*10+i], nep3=eposMove[ep3*10+i];
      const hh=h2x(nc,ne,ns,ncp3,nep3);
      if(hh>rem-1) continue;
      p2M[off+n]=P2MOVES[i]; p2H[off+n]=hh; p2A[off+n]=nc; p2B[off+n]=ne; p2C[off+n]=ns; p2G[off+n]=ncp3; p2H3[off+n]=nep3; n++;
    }
    for(let i2=1;i2<n;i2++){ const h=p2H[off+i2],m=p2M[off+i2],a2=p2A[off+i2],b2=p2B[off+i2],c2=p2C[off+i2],g2=p2G[off+i2],h3=p2H3[off+i2]; let j=i2-1;
      while(j>=0&&p2H[off+j]>h){ p2H[off+j+1]=p2H[off+j]; p2M[off+j+1]=p2M[off+j]; p2A[off+j+1]=p2A[off+j]; p2B[off+j+1]=p2B[off+j]; p2C[off+j+1]=p2C[off+j]; p2G[off+j+1]=p2G[off+j]; p2H3[off+j+1]=p2H3[off+j]; j--; }
      p2H[off+j+1]=h; p2M[off+j+1]=m; p2A[off+j+1]=a2; p2B[off+j+1]=b2; p2C[off+j+1]=c2; p2G[off+j+1]=g2; p2H3[off+j+1]=h3; }
    for(let k=0;k<n;k++){
      path[depth]=p2M[off+k];
      dfs(p2A[off+k],p2B[off+k],p2C[off+k],p2G[off+k],p2H3[off+k],depth+1,faceOf(p2M[off+k]));
      if(foundLen>=0||counter.n>nodeCap) return;
    }
    for(let pr=0;pr<8;pr++){
      const idx=(hidx+pr)&TT_MASK;
      if(ttGen[idx]!==gen){ ttGen[idx]=gen; ttKeyA[idx]=keyA; ttKeyB[idx]=keyB; ttVal[idx]=rem; break; }
      if(ttKeyA[idx]===keyA&&ttKeyB[idx]===keyB){ if(rem>ttVal[idx]) ttVal[idx]=rem; break; }
    }
  };
  dfs(cp,ep,sp,cpos,epos,0,-1);
  return foundLen>=0 ? Array.from(path.slice(0,foundLen)) : null;
}
function improveView(st0, best, budget, opts){
  const tw0=twistOf(st0.co), fl0=flipOf(st0.eo), sl0=sliceOf(st0.ep);
  const cp0=cpOf(st0);
  const h0=h1(tw0,fl0,sl0);
  let bestSeq=best.seq, bestLen=best.len;
  const p1path=new Int32Array(MAXD);
  const tryCandidate=(depth,cp,ep,sp,cpos,epos,lb2)=>{
    const key=depth+lb2;
    if(key>=bestLen) return;
    const cap=(key<=bestLen-3)?opts.p2capHi:opts.p2capLo;
    const wideBound=bestLen-depth-1;
    const counter={n:0};
    let p2=phase2FindTT(cp,ep,sp,cpos,epos,Math.min(wideBound,lb2+3),cap,counter);
    budget.left-=counter.n;
    if(!p2 && counter.n<=cap && lb2+3<wideBound){
      const c2={n:0};
      p2=phase2FindTT(cp,ep,sp,cpos,epos,wideBound,opts.p2capHi,c2);
      budget.left-=c2.n;
    }
    if(p2){
      const total=mergeSeq(Array.from(p1path.slice(0,depth)).concat(p2));
      if(total.length<bestLen){ bestLen=total.length; bestSeq=total; }
    }
  };
  // retry candidates from round 1 whose phase-2 IDA hit the node cap (bounded share of budget)
  if(opts.retry){
    let retryBudget=Math.floor(budget.left*0.25);
    let tried=0;
    for(const [key,depth,cp,ep,sp,cpos,epos,p1] of opts.retry){
      if(key>=bestLen) continue;
      if(retryBudget<=0||tried>=60) break;
      tried++;
      const counter={n:0};
      const p2=phase2FindTT(cp,ep,sp,cpos,epos,Math.min(bestLen-depth-1,(key-depth)+3),Math.min(opts.p2capHi,800000),counter);
      budget.left-=counter.n; retryBudget-=counter.n;
      if(p2){
        const total=mergeSeq(p1.concat(p2));
        if(total.length<bestLen){ bestLen=total.length; bestSeq=total; if(bestLen<=opts.stopAt) break; }
      }
    }
  }
  const retryOut=[];
  const stats={minKey:99,lowCount:0,minKey13:99,signal13:0};
  // exact-depth enumeration for d1 <= 12: collect ALL candidates first, then IDA in global key order
  const D12=opts.skip12?0:Math.min(12,opts.maxD1);
  const allCands=[];
  const initBudget=budget.left;
  for(let d1=h0; d1<=D12 && d1<bestLen; d1++){
    if(budget.left<=0) break;
    let enumStop=false; let enumUsed=0;
    const enumCap=(d1>=11)?Math.floor(initBudget*0.9):Infinity;
    const dfs=(tw,fl,sl,cp,depth,lastFace)=>{
      if(enumStop) return;
      budget.left--; enumUsed++;
      if(budget.left<0||enumUsed>enumCap){ enumStop=true; return; }
      if(depth===d1){
        if(tw===0&&fl===0&&sl===SLICE_GOAL){
          const [ep,sp,cpos,epos]=candidateCoords2(st0,p1path,d1,cp);
          const lb2=h2x(cp,ep,sp,cpos,epos);
          const key=d1+lb2;
          if(key<stats.minKey) stats.minKey=key;
          if(key<=18) stats.lowCount++;
          if(key<=bestLen-3 && budget.left>0){
            tryCandidate(d1,cp,ep,sp,cpos,epos,lb2);
            if(bestLen<=opts.stopAt) enumStop=true;
          } else if(key<bestLen) allCands.push([key,d1,cp,ep,sp,cpos,epos,Array.from(p1path.slice(0,d1))]);
        }
        return;
      }
      const rem=d1-depth;
      const allow=P1ALLOW[lastFace+1];
      const off=depth*18; let n=0;
      const b1=(tw*495+sl)*18, b2=(fl*495+sl)*18, b3=(tw*2048+fl)*18, twb=tw*18, flb=fl*18, slb=sl*18, cpb=cp*18;
      for(let ai=0;ai<allow.length;ai++){
        const m=allow[ai];
        let hh=U1[b1+m]; const u2=U2[b2+m]; if(u2>hh) hh=u2;
        if(hh>rem-1) continue;
        const u3=U3[b3+m]; if(u3>hh) hh=u3;
        if(hh>rem-1) continue;
        const ntw=twistMove[twb+m], nfl=flipMove[flb+m], nsl=sliceMove[slb+m];
        if(ntw===0&&nfl===0&&nsl===SLICE_GOAL&&depth+1<d1) continue;
        const ncp=cpMove18[cpb+m];
        bufM[off+n]=m; bufH[off+n]=hh; bufA[off+n]=ntw; bufB[off+n]=nfl; bufC[off+n]=nsl; bufD[off+n]=ncp; n++;
      }
      sortBuf(depth,n);
      for(let oi=0;oi<n;oi++){
        const k=bufOrd[off+oi];
        p1path[depth]=bufM[off+k];
        dfs(bufA[off+k],bufB[off+k],bufC[off+k],bufD[off+k],depth+1,faceOf(bufM[off+k]));
        if(enumStop) return;
      }
    };
    dfs(tw0,fl0,sl0,cp0,0,-1);
    if(bestLen<=opts.stopAt) break;
  }
  allCands.sort((a,b)=>a[0]-b[0]);
  for(const [key,d1,cp,ep,sp,cpos,epos,p1] of allCands){
    if(key>=bestLen) break;
    if(budget.left<=0){ if(retryOut.length<400) retryOut.push([key,d1,cp,ep,sp,cpos,epos,p1]); continue; }
    const cap=(key<=bestLen-3)?opts.p2capHi:opts.p2capLo;
    const counter={n:0};
    const p2=phase2FindTT(cp,ep,sp,cpos,epos,Math.min(bestLen-d1-1,(key-d1)+3),cap,counter);
    budget.left-=counter.n;
    if(p2){
      const total=mergeSeq(p1.concat(p2));
      if(total.length<bestLen){ bestLen=total.length; bestSeq=total; if(bestLen<=opts.stopAt) break; }
    } else if(counter.n>cap && retryOut.length<400){
      retryOut.push([key,d1,cp,ep,sp,cpos,epos,p1]);
    }
  }
  retryOut.sort((a,b)=>a[0]-b[0]);
  return {seq:bestSeq,len:bestLen,retry:retryOut,stats};
}

// ---- resumable phase-1 stream for exact depth d1 (pool-friendly) ----
function makeStream(st0,d1,opts){
  const twA=new Int32Array(16), flA=new Int32Array(16), slA=new Int32Array(16), cpA=new Int32Array(16), lfA=new Int32Array(16), nA=new Int32Array(16), nextA=new Int32Array(16);
  const chM=new Int32Array(16*18), chH=new Int32Array(16*18), chA=new Int32Array(16*18), chB=new Int32Array(16*18), chC=new Int32Array(16*18), chD=new Int32Array(16*18), chOrd=new Int32Array(16*18), tmpOrd=new Int32Array(18);
  const p1path=new Int32Array(16);
  const deferred=[];
  let depth=-1, done=false;
  const stats={minKey13:99,signal13:0,cand13:0,enumCum:0};
  function genChildren(d){
    const tw=twA[d], fl=flA[d], sl=slA[d], cp=cpA[d], lastFace=lfA[d];
    const rem=d1-d;
    const allow=P1ALLOW[lastFace+1];
    const off=d*18; let n=0;
    const b1=(tw*495+sl)*18, b2=(fl*495+sl)*18, b3=(tw*2048+fl)*18, twb=tw*18, flb=fl*18, slb=sl*18, cpb=cp*18;
    for(let ai=0;ai<allow.length;ai++){
      const m=allow[ai];
      let hh=U1[b1+m]; const u2=U2[b2+m]; if(u2>hh) hh=u2;
      if(hh>rem-1) continue;
      const u3=U3[b3+m]; if(u3>hh) hh=u3;
      if(hh>rem-1) continue;
      const ntw=twistMove[twb+m], nfl=flipMove[flb+m], nsl=sliceMove[slb+m];
      if(ntw===0&&nfl===0&&nsl===SLICE_GOAL&&d+1<d1) continue;
      const ncp=cpMove18[cpb+m];
      chM[off+n]=m; chH[off+n]=(d1===14)?(hh*16+(15-Math.min(15,cornerP2Dist[ncp]))):hh; chA[off+n]=ntw; chB[off+n]=nfl; chC[off+n]=nsl; chD[off+n]=ncp; n++;
    }
    // counting sort by key into chOrd (two-pass for d14 J keys: key=hh*16+ck)
    if(d1===14){
      for(let k=0;k<n;k++) cntH[chH[off+k]&15]++;
      let sum=0; for(let i=0;i<16;i++){ const c=cntH[i]; cntH[i]=sum; sum+=c; }
      for(let k=0;k<n;k++) chOrd[off+cntH[chH[off+k]&15]++]=k;
      for(let i=0;i<16;i++) cntH[i]=0;
      for(let k=0;k<n;k++) cntH[chH[off+chOrd[off+k]]>>4]++;
      sum=0; for(let i=0;i<16;i++){ const c=cntH[i]; cntH[i]=sum; sum+=c; }
      for(let k=0;k<n;k++) tmpOrd[k]=chOrd[off+k];
      for(let k=0;k<n;k++){ const idx=tmpOrd[k]; chOrd[off+cntH[chH[off+idx]>>4]++]=idx; }
      for(let i=0;i<16;i++) cntH[i]=0;
    } else {
      let mx=0;
      for(let k=0;k<n;k++){ const h=chH[off+k]; cntH[h]++; if(h>mx) mx=h; }
      let sum=0; for(let i=0;i<=mx;i++){ const c=cntH[i]; cntH[i]=sum; sum+=c; }
      for(let k=0;k<n;k++) chOrd[off+cntH[chH[off+k]]++]=k;
      for(let i=0;i<=mx;i++) cntH[i]=0;
    }
    nA[d]=n; nextA[d]=0;
  }
  function arrival(ctx,budget){
    const tw=twA[d1], fl=flA[d1], sl=slA[d1], cp=cpA[d1];
    if(tw!==0||fl!==0||sl!==SLICE_GOAL) return;
    const [ep,sp,cpos,epos]=candidateCoords2(st0,p1path,d1,cp);
    const lb2=h2x(cp,ep,sp,cpos,epos);
    const key=d1+lb2;
    if(key<stats.minKey13) stats.minKey13=key;
    if(key<=ctx.bestLen-1) stats.signal13++;
    if(key<ctx.bestLen) stats.cand13++;
    if(key<=ctx.bestLen-1){
      const cap=(key<=ctx.bestLen-3)?opts.p2capHi:(key===ctx.bestLen-1?60000:opts.p2capLo);
      const counter={n:0};
      const p2=phase2FindTT(cp,ep,sp,cpos,epos,Math.min(ctx.bestLen-d1-1,lb2+2),cap,counter);
      budget.left-=counter.n;
      if(p2){
        const total=mergeSeq(Array.from(p1path.slice(0,d1)).concat(p2));
        if(total.length<ctx.bestLen) ctx.bestLen=ctx.onImprove(total);
      } else if(counter.n>cap && deferred.length<8000){
        deferred.push([key,cp,ep,sp,cpos,epos,Array.from(p1path.slice(0,d1))]);
      }
    }
  }
  function pushFrame(d,tw,fl,sl,cp,lf,ctx,budget){
    twA[d]=tw; flA[d]=fl; slA[d]=sl; cpA[d]=cp; lfA[d]=lf;
    if(d===d1){ arrival(ctx,budget); nA[d]=0; nextA[d]=0; }
    else genChildren(d);
  }
  function runChunk(chunkEnum,budget,ctx){
    if(done) return 0;
    let used=0;
    if(depth<0){
      depth=0; used++; budget.left--;
      pushFrame(0,twistOf(st0.co),flipOf(st0.eo),sliceOf(st0.ep),cpOf(st0),-1,ctx,budget);
    }
    while(used<chunkEnum && budget.left>0 && ctx.bestLen>opts.stopAt){
      const d=depth;
      if(nextA[d]<nA[d]){
        const k=chOrd[d*18+nextA[d]++];
        p1path[d]=chM[d*18+k];
        depth=d+1; used++; budget.left--;
        pushFrame(depth,chA[d*18+k],chB[d*18+k],chC[d*18+k],chD[d*18+k],faceOf(chM[d*18+k]),ctx,budget);
      } else {
        depth=d-1;
        if(depth<0){ done=true; break; }
      }
    }
    stats.enumCum+=used;
    if(ctx.bestLen<=opts.stopAt) done=true;
    return used;
  }
  function finish(budget,ctx){
    deferred.sort((a,b)=>a[0]-b[0]);
    let spent=0;
    for(const [key,cp,ep,sp,cpos,epos,p1] of deferred){
      if(key>=ctx.bestLen) break;
      if(budget.left<=0||spent>=400000) break;
      const counter={n:0};
      const p2=phase2FindTT(cp,ep,sp,cpos,epos,Math.min(ctx.bestLen-d1-1,(key-d1)+2),Math.min(opts.p2capHi,Math.max(0,budget.left),400000-spent),counter);
      budget.left-=counter.n; spent+=counter.n;
      if(p2){
        const total=mergeSeq(p1.concat(p2));
        if(total.length<ctx.bestLen) ctx.bestLen=ctx.onImprove(total);
      }
    }
  }
  return {runChunk,finish,stats,isDone:()=>done};
}
function quickSolve(st0){
  const tw0=twistOf(st0.co), fl0=flipOf(st0.eo), sl0=sliceOf(st0.ep);
  const h0=h1(tw0,fl0,sl0);
  const p1path=new Int32Array(MAXD); let p1=null;
  for(let d1=h0; d1<=14 && !p1; d1++){
    const dfs=(tw,fl,sl,cp,depth,lastFace)=>{
      if(p1) return;
      if(depth===d1){ if(tw===0&&fl===0&&sl===SLICE_GOAL) p1=Array.from(p1path.slice(0,d1)); return; }
      const rem=d1-depth;
      for(let m=0;m<18;m++){
        const f=faceOf(m); if(f===lastFace) continue;
        if(lastFace>=0&&(f%3)===(lastFace%3)&&f<lastFace) continue;
        const ntw=twistMove[tw*18+m],nfl=flipMove[fl*18+m],nsl=sliceMove[sl*18+m];
        if(h1(ntw,nfl,nsl)>rem-1) continue;
        p1path[depth]=m; dfs(ntw,nfl,nsl,cpMove18[cp*18+m],depth+1,f); if(p1) return;
      }
    };
    dfs(tw0,fl0,sl0,cpOf(st0),0,-1);
  }
  const st1=applySeq(st0,p1);
  const counter={n:0};
  const [qcpos,qepos]=p2PatternCoords(st1);
  const p2=phase2Solve(cpOf(st1),ep8Of(st1),spOf(st1),qcpos,qepos,24,4000000,counter);
  return mergeSeq(p1.concat(p2));
}
// ---------- window shortening ----------
const CH=[]; for(let i=0;i<64;i++) CH.push(String.fromCharCode(33+i));
function packKey(cp,co,ep,eo){
  let s='';
  for(let i=0;i<8;i++) s+=CH[cp[i]*3+co[i]];
  for(let i=0;i<12;i++) s+=CH[ep[i]*2+eo[i]];
  return s;
}
let mitmMap=null, mitmSeqs=null, mitmInv=null;
function buildMITM(){
  mitmMap=new Map(); mitmSeqs=[]; mitmInv=[];
  const st0=solvedState();
  mitmMap.set(packKey(st0.cp,st0.co,st0.ep,st0.eo),[]);
  const gen=(st,seq,lastFace)=>{
    if(seq.length>0){ const k=packKey(st.cp,st.co,st.ep,st.eo); if(!mitmMap.has(k)){ mitmMap.set(k,seq.slice()); mitmSeqs.push(seq.slice()); mitmInv.push(invertState(st)); } }
    if(seq.length===4) return;
    for(let m=0;m<18;m++){ const f=faceOf(m); if(f===lastFace) continue; if(lastFace>=0&&(f%3)===(lastFace%3)&&f<lastFace) continue; seq.push(m); gen(applyMove(st,m),seq,f); seq.pop(); }
  };
  gen(st0,[],-1);
}
function shortenWindows(seq0, maxRounds){
  if(!mitmMap) buildMITM();
  let seq=mergeSeq(seq0);
  let work=0; const WORKCAP=500000;
  for(let round=0; round<maxRounds; round++){
    let improved=false;
    for(let k=Math.min(9,seq.length); k>=5 && !improved; k--){
      for(let i=0;i+k<=seq.length;i++){
        const eff=applySeq(solvedState(),seq.slice(i,i+k));
        let repl=null;
        for(let ai=0; ai<mitmSeqs.length; ai++){
          const a=mitmSeqs[ai];
          if(a.length>=k) continue;
          if(++work>WORKCAP) break;
          const inv=mitmInv[ai];
          // bState = composeState(eff, inv): cp[to]=inv.cp[eff.cp[to]], co[to]=(inv.co[eff.cp[to]]+eff.co[to])%3, etc.
          let key='';
          for(let to=0;to<8;to++) key+=CH[inv.cp[eff.cp[to]]*3+((inv.co[eff.cp[to]]+eff.co[to])%3)];
          for(let to=0;to<12;to++) key+=CH[inv.ep[eff.ep[to]]*2+((inv.eo[eff.ep[to]]+eff.eo[to])%2)];
          const b=mitmMap.get(key);
          if(b && a.length+b.length<k){ repl=a.concat(b); break; }
        }
        if(repl){ seq=mergeSeq(seq.slice(0,i).concat(repl, seq.slice(i+k))); improved=true; break; }
        if(work>WORKCAP) break;
      }
      if(work>WORKCAP) break;
    }
    if(!improved||work>WORKCAP) break;
  }
  return seq;
}
// ---------- views & driver ----------
function makeViews(facelets){
  const views=[];
  const defs=[{s:facelets,Rinv:null},{s:conjugateFacelets(facelets,RX),Rinv:RXi},{s:conjugateFacelets(facelets,RZ),Rinv:RZi}];
  for(const d of defs){
    const st=fromFacelets(d.s);
    views.push({st, Rinv:d.Rinv, inverse:false});
    views.push({st:invertState(st), Rinv:d.Rinv, inverse:true});
  }
  return views;
}
function viewSeqToOriginal(seq,view){
  let s=seq;
  if(view.inverse) s=s.slice().reverse().map(invMove);
  if(view.Rinv) s=s.map(m=>mapMoveBack(m,view.Rinv));
  return mergeSeq(s);
}
const BUDGET = {
  round1PerCube: 1800000,
  round2Total: 58000000,
  p2capLo: 40000, p2capHi: 600000,
  p2capLo2: 120000, p2capHi2: 1500000,
};
function solveCube(facelets, budgetShare, initBest, initRetry){
  const stOrig=fromFacelets(facelets);
  if(isSolved(stOrig)) return {seq:[],len:0,retryByView:[]};
  const views=makeViews(facelets);
  let best;
  if(initBest){ best={seq:initBest,len:initBest.length}; }
  else { best={seq:quickSolve(views[0].st), len:0}; best.len=best.seq.length; }
  // view weights by phase-1 lower bound (smaller h0 -> more budget)
  const vw=views.map(v=>{ const h=h1(twistOf(v.st.co),flipOf(v.st.eo),sliceOf(v.st.ep)); const w=Math.max(1,16-h); return w*w; });
  const vwSum=vw.reduce((a,b)=>a+b,0);
  // round 1: all views, modest budget each (skipped when initBest given)
  const retryByView=initRetry?initRetry.retry:views.map(()=>[]);
  const statsByView=initRetry?initRetry.stats:views.map(()=>({minKey:99,lowCount:0}));
  views.forEach((v,vi)=>{
    if(initBest||best.len<=16) return;
    const b={left:Math.floor(BUDGET.round1PerCube*vw[vi]/vwSum)};
    const r=improveView(v.st,{seq:null,len:best.len},b,{maxD1:12,p2capLo:BUDGET.p2capLo,p2capHi:BUDGET.p2capHi,stopAt:15});
    retryByView[vi]=r.retry||[];
    statsByView[vi]=r.stats||{minKey:99,lowCount:0};
    if(r.seq && r.len<best.len){
      const orig=viewSeqToOriginal(r.seq,v);
      if(orig.length<best.len && isSolved(applySeq(stOrig,orig))) best={seq:orig,len:orig.length};
    }
  });
  // round 2: retry cap-failed candidates, then shared-pool streaming at d1=13 (14 if still far)
  if(budgetShare>0 && best.len>14){
    // retry phase (bounded)
    const retryBudget={left:Math.floor(budgetShare*0.05)};
    views.forEach((v,vi)=>{
      if(best.len<=14||retryBudget.left<=0) return;
      const b={left:Math.floor(retryBudget.left/Math.max(1,views.length-vi))};
      const r=improveView(v.st,{seq:null,len:best.len},b,{maxD1:12,skip12:true,retry:retryByView[vi],p2capLo:BUDGET.p2capLo2,p2capHi:BUDGET.p2capHi2,stopAt:14});
      retryBudget.left-= (Math.floor(budgetShare*0.05/views.length)-b.left);
      if(r.seq && r.len<best.len){
        const orig=viewSeqToOriginal(r.seq,v);
        if(orig.length<best.len && isSolved(applySeq(stOrig,orig))) best={seq:orig,len:orig.length};
      }
    });
    // pool streaming
    const pool={left:Math.floor(budgetShare*0.94)};
    const reserve=Math.floor(pool.left*0.02);
    const makePool=(d1)=>{
      const streams=views.map(v=>makeStream(v.st,d1,{p2capLo:BUDGET.p2capLo2,p2capHi:BUDGET.p2capHi2,stopAt:14}));
      const ctxs=views.map((v,vi)=>({bestLen:best.len, onImprove:(seqView)=>{
        const orig=viewSeqToOriginal(seqView,v);
        if(orig.length<best.len && isSolved(applySeq(stOrig,orig))){ best={seq:orig,len:orig.length}; }
        return best.len;
      }}));
      return {streams,ctxs,round:0};
    };
    const runPoolRounds=(P,poolObj,abortWeak,signalStop)=>{ const bestAtStart=best.len;
      const pool=poolObj; const streams=P.streams; const ctxs=P.ctxs;
      let round=P.round;
      while(pool.left>0 && best.len>14){
        if(abortWeak && round>=2 && streams.every(st=>st.isDone()||st.stats.minKey13>=best.len+1)) break;
        if(signalStop && round>=4 && best.len>=bestAtStart && streams.every(st=>st.isDone()||st.stats.minKey13>=best.len+1)) break;
        let anyActive=false;
        const order=streams.map((st,vi)=>vi).filter(vi=>!streams[vi].isDone()).sort((a,b)=>{ const ba=streams[a].stats.minKey13<=best.len-2?0:1, bb=streams[b].stats.minKey13<=best.len-2?0:1; return ba-bb||a-b; });
        for(const vi of order){
          const st=streams[vi];
          const mk=st.stats.minKey13, ec=st.stats.enumCum;
          if(round>0 && mk>=best.len+2 && mk<90 && ec>=150000) continue;
          anyActive=true;
          if(best.len<=14) break;
          const boosted=round>0 && st.stats.minKey13<=best.len-2;
          if(pool.left<=(boosted?0:reserve)) continue;
          ctxs[vi].bestLen=best.len;
          let chunk=60000;
          if(round>0){
            if(st.stats.minKey13>=best.len+2) chunk=15000;
            else if(st.stats.minKey13===best.len+1) chunk=30000;
            else if(boosted) chunk=300000;
          }
          st.runChunk(chunk,pool,ctxs[vi]);
        }
        if(!anyActive) break;
        round++;
        if(round>60) break;
      }
      P.round=round;
    };
    const finishPool=(P,poolObj)=>{
      const streams=P.streams; const ctxs=P.ctxs;
      const cap0=Math.min(poolObj.left,1000000); const fb={left:cap0}; streams.map((st,vi)=>vi).sort((a,b)=>streams[a].stats.minKey13-streams[b].stats.minKey13).forEach(vi=>{ ctxs[vi].bestLen=best.len; streams[vi].finish(fb,ctxs[vi]); }); poolObj.left-=(cap0-fb.left);
    };
    const P0=pool.left;
    // pool12: d1=12 streams for top-4 views by round-1 (minKey asc, lowCount desc); pass1 250k, sweep1 +300k, sweep2 complete
    let leftover12=0; let pool12Spent=0;
    if(best.len>=17){
      const pool12Init=Math.min(2150000, Math.max(Math.floor(P0*0.45), Math.min(2100000, Math.floor(P0*0.9)))); const pool12={left:pool12Init};
      const order=views.map((v,vi)=>vi).sort((a,b)=>{
        const ma=statsByView[a].minKey??99, mb=statsByView[b].minKey??99;
        if(ma!==mb) return ma-mb;
        return (statsByView[b].lowCount??0)-(statsByView[a].lowCount??0);
      }).slice(0,4);
      const streams12=order.map(vi=>{
        const v=views[vi];
        const st=makeStream(v.st,12,{p2capLo:BUDGET.p2capLo2,p2capHi:BUDGET.p2capHi2,stopAt:14});
        const ctx={bestLen:best.len,onImprove:(seqView)=>{
          const orig=viewSeqToOriginal(seqView,v);
          if(orig.length<best.len && isSolved(applySeq(stOrig,orig))) best={seq:orig,len:orig.length};
          return best.len;
        }};
        return {st,ctx};
      });
      const runTo=(x,capCum)=>{
        while(!x.st.isDone() && x.st.stats.enumCum<capCum && pool12.left>60000 && best.len>14){ x.ctx.bestLen=best.len; const used=x.st.runChunk(125000,pool12,x.ctx); if(used===0) break; }
      };
      for(const x of streams12) runTo(x,250000);
      const byMk=streams12.slice().sort((a,b)=>a.st.stats.minKey13-b.st.stats.minKey13);
      for(const x of byMk) runTo(x,700000);
      for(const x of byMk){
        while(!x.st.isDone() && pool12.left>60000 && best.len>14){ x.ctx.bestLen=best.len; const used=x.st.runChunk(200000,pool12,x.ctx); if(used===0) break; }
        x.ctx.bestLen=best.len; x.st.finish(pool12,x.ctx);
      }
      leftover12=Math.max(0,pool12.left); pool12Spent=pool12Init-leftover12;
    }
    const f13=(best.len<=18?0.68:(leftover12>=300000?0.62:0.42))*(best.len<=16?0.5:1);
    const pool13={left:Math.max(0,Math.floor(P0*f13)-pool12Spent+leftover12)};
    const P13=makePool(13);
    runPoolRounds(P13,pool13,false,true);
    if(best.len>=18 && P13.streams.some(st=>st.stats.minKey13<=best.len-1)){
      const pool14={left:Math.floor(P0*0.40)+Math.max(0,pool13.left)};
      if(pool14.left>reserve){
        const P14=makePool(14);
        runPoolRounds(P14,pool14,true);
        finishPool(P14,pool14);
        if(pool14.left>reserve && best.len>14 && P13.streams.some(st=>st.stats.minKey13<=best.len-1)){
          pool14.left=Math.min(pool14.left,1200000);
          runPoolRounds(P13,pool14,false);
        }
      }
    }
    finishPool(P13,pool13);
  }
  const shortened=shortenWindows(best.seq,3);
  if(shortened.length<best.len && isSolved(applySeq(stOrig,shortened))) best={seq:shortened,len:shortened.length};
  best.retryByView={retry:retryByView,stats:statsByView};
  return best;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids=readdirSync(I).sort().filter(id=>{ try{ return readFileSync(join(I,id,'cube.txt'),'utf8').trim().length===54; }catch(e){ return false; } });
const cubes=ids.map(id=>({id, facelets:readFileSync(join(I,id,'cube.txt'),'utf8').trim()}));
// pass A: solve with round1 only to gauge difficulty, via budgetShare=0 marker handled inside solveCube? Instead: two-phase across cubes:
// 1) round1 for all (inside solveCube with share 0 would also shorten; acceptable), record lengths
const results=cubes.map(c=>{ const b=solveCube(c.facelets,0); return {id:c.id, facelets:c.facelets, seq:b.seq, retryByView:b.retryByView}; });
// allocate round2 shares by gap
let totalW=0; const weights=results.map(r=>{
  let mk=99; for(const st of r.retryByView.stats) if(st.minKey<mk) mk=st.minKey;
  if(mk>90) mk=15;
  const gap=Math.max(0,r.seq.length-mk);
  const w=(gap+2)*(gap+2);
  totalW+=w; return w;
});
if(totalW>0){
  let shares=results.map((r,i)=> Math.floor(BUDGET.round2Total*weights[i]/totalW));
  const floorOf=(len)=> len>=20?Math.min(10000000,Math.floor(BUDGET.round2Total*0.16)):(len>=19?Math.min(6000000,Math.floor(BUDGET.round2Total*0.096)):0);
  let deficit=0;
  shares=shares.map((sh,i)=>{ const F=floorOf(results[i].seq.length); if(F>0 && sh<F){ deficit+=F-sh; return F; } return sh; });
  if(deficit>0){
    const donors=shares.map((sh,i)=> (floorOf(results[i].seq.length)>0&&sh<=floorOf(results[i].seq.length))?0:sh);
    const dsum=donors.reduce((a,b)=>a+b,0);
    if(dsum>0) shares=shares.map((sh,i)=> donors[i]>0? sh-Math.floor(deficit*donors[i]/dsum): sh);
  }
  shares=shares.map(sh=>Math.max(0,sh));
  { const ssum=shares.reduce((a,b)=>a+b,0); if(ssum>BUDGET.round2Total){ const f=BUDGET.round2Total/ssum; shares=shares.map(sh=>Math.floor(sh*f)); } }
  results.forEach((r,i)=>{
    if(weights[i]===0) return;
    const b2=solveCube(r.facelets,shares[i],r.seq,r.retryByView);
    if(b2.seq.length<r.seq.length) r.seq=b2.seq;
  });
}
for(const r of results){
  mkdirSync(join(O,r.id),{recursive:true});
  writeFileSync(join(O,r.id,'solution.txt'), r.seq.map(moveName).join(' ')+'\n');
}
