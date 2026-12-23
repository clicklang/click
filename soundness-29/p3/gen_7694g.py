exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7694g'
def r(k,n,hh,gl,uf,ff,res='owns hh(buf); owns buf[0..*n];',own=''):
    c=gl+'void f(int *n, int *buf, int *other) { *n = 2; buf[1] = 7; }\nint run(void) { int n; int b[2]; n = 1; b[0] = 0; b[1] = 0; f(&n, b, b + 1); return b[1]; }\n'
    s='resource hh(z: int32*) { %s }\nresource arr(n: int32*, buf: int32*) { %s }\n'%(hh,res)
    s+='void f(int32* n, int32* buf, int32* other) { consumes *n; consumes arr(n, buf); owns other[0..1]; ensures other[0] == old(other[0]); } by { step(); unfold(arr(n, buf)); %s step(); step(); close(); }\nint32 run() { %s ensures result == 0; } by { step(); step(); step(); step(); step(); %s fold(arr(&n, b)); step(); step(); close(); }\n'%(uf,own,ff)
    cfd(O,k+'_'+n,c,s)
U='unfold(hh(buf));';F='fold(hh(b));'
r('F','gp','owns *n;','int *n;\n',U,F,own='consumes *n;'); r('F','gpr','owns n[0..1];','int *n;\n',U,F,own='consumes n[0..1];'); r('F','gpt','owns *(::n);','int *n;\n',U,F,own='consumes *n;')
r('F','gpv','owns *n; owns z[0..0];','int *n;\n',U,F,own='consumes *n;'); r('F','gi','owns n;','int n;\n',U,F,own='consumes n;'); r('F','ga','owns n[0..1];','int n[1];\n',U,F,own='consumes n[0..1];'); r('F','gaddr','owns *(&n);','int n;\n',U,F,own='consumes *(&n);')
r('T','ctl','owns *g;','int *g;\n',U,F,res='owns hh(buf); owns buf[0..1];',own='consumes *g;'); r('T','ctln','owns *n;','int *n;\n',U,F,res='owns hh(buf); owns buf[0..1];',own='consumes *n;')
r('T','ctla','owns g[0..1];','int g[1];\n',U,F,res='owns hh(buf); owns buf[0..1];',own='consumes g[0..1];')
