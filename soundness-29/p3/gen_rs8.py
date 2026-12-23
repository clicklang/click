import os,itertools,random
random.seed(8)
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7708/'; os.makedirs(B,exist_ok=True)
T={'int8':(8,1),'uint8':(8,0),'int16':(16,1),'uint16':(16,0),'int32':(32,1),'uint32':(32,0),'int64':(64,1),'uint64':(64,0)}
def wrap(v,t):
    b,s=T[t]; v&=(1<<b)-1
    return v-(1<<b) if s and v>>(b-1) else v
def prom(t): return 'int32' if T[t][0]<32 else t
def com(a,b):
    a,b=prom(a),prom(b)
    if a==b: return a
    if T[a][0]==T[b][0]: return a if not T[a][1] else b
    return a if T[a][0]>T[b][0] else b
def cmp(op,l,r):
    t=com(l[1],r[1]); a,b=wrap(l[0],t),wrap(r[0],t)
    return a<b if op=='<' else a<=b
S={'int32':'','uint32':'u32','int64':'i64','uint64':'u64'}
def corners(t):
    b,s=T[t]; m=(1<<b)
    c=[0,1,2,5,m//2-1,m//2,m//2+1,m-1,m-2,m-8]
    return sorted({wrap(v,t) for v in c})
cases=[]
for rt in ('int32','uint32','uint64'):
  for xt in ('int8','uint8','int16','uint16','int32','uint32','int64','uint64'):
    for lo in (None,'plain','cast'):
      for hi in ('plain','casti','castr','le1'):
        for nn in (0,1):
          if lo=='cast' and xt in('uint8','uint16','uint32','uint64'): continue
          cases.append((rt,xt,lo,hi,nn))
def truth(c):
    rt,xt,lo,hi,nn=c; bad=None
    for n in corners(rt):
      for x in corners(xt):
        X=(x,xt); N=(n,rt); Z=(0,'int32')
        if nn and not cmp('<=',Z,N): continue
        if lo=='plain' and not cmp('<=',Z,X): continue
        if lo=='cast' and not cmp('<=',(0,'uint32'),(wrap(x,'uint32'),'uint32')): continue
        if hi=='plain' and not cmp('<',X,N): continue
        if hi=='casti' and not cmp('<',(wrap(x,rt),rt),N): continue
        if hi=='castr' and not cmp('<',X,(wrap(n,prom(xt)),prom(xt))): continue
        if hi=='le1':
            t=com(xt,'int32'); s=x+1
            if T[t][1] and s!=wrap(s,t): continue
            if not cmp('<=',(wrap(s,t),t),N): continue
        if not (0<=x<n): bad=(n,x); return bad
    return None
for i,c in enumerate(cases):
    rt,xt,lo,hi,nn=c; bad=truth(c); g=[]
    if nn: g.append('0 <= n')
    if lo=='plain': g.append('0 <= x')
    if lo=='cast': g.append('0u32 <= (x as uint32)')
    g.append({'plain':'x < n','casti':'(x as %s) < n'%rt,'castr':'x < (n as %s)'%prom(xt),'le1':'x + 1 <= n'}[hi])
    n='%s_%s_%s_%s_%s_%d'%('F' if bad else 'T',rt,xt,lo or 'no',hi,nn); os.makedirs(B+n,exist_ok=True)
    open(B+n+'/p.click','w').write('resource r(p: int32*, n: %s, x: %s) { owns p[%s..n]; fact %s; fact p[x] == 5; }\ntheorem unused(x: int32) { ensures x == x by { close(); } }\n'%(rt,xt,'0'+S[rt] if S[rt] else '0',' and '.join(g))); open(B+n+'/e','w').write('%s %s'%(c,bad))
print(len(cases))
