exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7694g'
def r(k,n,hh,gl,uf,ff,res='owns hh(buf); owns buf[0..*n];',own=''):
    c=gl+'void f(int *n, int *buf, int *other) { *n = 2; buf[1] = 7; }\nint run(void) { int n; int b[2]; n = 1; b[0] = 0; b[1] = 0; f(&n, b, b + 1); return b[1]; }\n'
    s='resource hh(z: int32*) { %s }\nresource arr(n: int32*, buf: int32*) { %s }\n'%(hh,res)
    s+='void f(int32* n, int32* buf, int32* other) { consumes *n; consumes arr(n, buf); owns other[0..1]; ensures other[0] == old(other[0]); } by { step(); unfold(arr(n, buf)); %s step(); step(); close(); }\nint32 run() { %s ensures result == 0; } by { step(); step(); step(); step(); step(); %s fold(arr(&n, b)); step(); step(); close(); }\n'%(uf,own,ff)
    cfd(O,k+'_'+n,c,s)
U='unfold(hh(buf));';F='fold(hh(b));'




O='7694h'
for i,h in enumerate(['owns *(n as (int32*));','owns (n as (int32*))[0..1];','owns *((n as (int32*)) + 0);']):
    w='consumes *n;'
    r('F','cp%d'%i,h,'int *n;\n',U,F,own=w)
    r('F','cx%d'%i,h,'extern int *n;\n',U,F,own=w)
    r('T','cc%d'%i,h.replace('n as','g as'),'int *g;\n',U,F,res='owns hh(buf); owns buf[0..1];',own='consumes *g;')
    r('F','cv%d'%i,h.replace('n as','n as'),'int n;\n',U,F,own='consumes n;')
