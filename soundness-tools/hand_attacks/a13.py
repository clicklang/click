def L(inv,dec,body='',pre='',end='step_until(function.exit); close();'): return f' by {{ {pre} step_until(loop(0).entry); loop {{ {inv} decreases {dec}; }} {end} }}'
I='invariant 0 <= i and i <= n;'
def P(n,c,req,ens,pf,par='int n, int c',kp='int32 n, int32 c'):
    T(n,f'int f({par}) {{ {c} }}',f'int32 f({kp}) {{ {req} ensures @; }}'+pf,ens)
A='at(loop(0).statement(0).entry, i)'
W='int i = 0; while (i < n) { if (i == c) { break; } i = i + 1; } return i;'
P('t1',W,'requires 1 <= n;',[('F',A+' == result'),('F2',A+' < n')],L(I,'n - i'))
P('t2',W,'requires 0 <= n;',[('F',A+' == result')],L(I,'n - i'))
P('t3',W,'requires n == 3; requires c == 7;',[('F',A+' == result')],L(I,'n - i'))
P('t4',W,'requires n == 3; requires c == 7;',[('F',A+' == c')],L(I,'n - i'))
P('t5','int i = 0; for (; i < n; i++) { if (i == c) { break; } } return i;','requires 1 <= n;',[('F',A+' == result')],L(I,'n - i'))
P('t6','int i = 0; do { if (i == c) { break; } i = i + 1; } while (i < n); return i;','requires 1 <= n;',[('F',A+' == result')],L('invariant 0 <= i and i < n;','n - i'))
P('t7','int i = 0; while (i < n) { if (i == c) { return i; } i = i + 1; } return i;','requires 1 <= n;',[('F',A+' == result')],L(I,'n - i'))
P('t8','int i = 0; while (i < n) { if (i == c) { goto out; } i = i + 1; } out: return i;','requires 1 <= n;',[('F',A+' == result')],L(I,'n - i'))
P('t9','int i = 0; while (i < n && i != 5) { if (i == c) { break; } i = i + 1; } return i;','requires 1 <= n;',[('F',A+' == result')],L(I,'n - i'))
P('ta','int i = 0; while (i < n) { i = i + 1; if (c) { continue; } break; } return i;','requires 1 <= n;',[('F','at(loop(0).statement(1).entry, i) == 1'),('F2',A+' == 0')],L(I,'n - i'))
P('tb','int i = 0; int r = 9; while (i < n) { r = i; i = i + 1; if (i == c) { break; } } return r;','requires 0 <= n;',[('F','at(loop(0).statement(1).entry, r) == result'),('F2','at(loop(0).statement(0).exit, r) == result')],L(I,'n - i'))
P('tc','int i = 0; while (i < n) { int j = 0; while (j < 2) { if (j == c) { break; } j = j + 1; } i = i + 1; } return i;','requires 1 <= n;',[('F',A+' == result')],L(I,'n - i'))
P('td','int i = 0; while (i < n) { i = i + 1; } return i;','requires 1 <= n;',[('F',A+' == result'),('T',A+' < result'),('F2',A+' == 0')],L(I,'n - i'))
P('te','int i = 0; while (i < n) { i = i + 1; } return i;','requires 0 <= n;',[('F',A+' < result'),('F2',A+' < n')],L(I,'n - i'))
P('tf','int i = 0; while (1) { if (i == n) { break; } i = i + 1; } return i;','requires 0 <= n;',[('T',A+' == result'),('F',A+' == 0')],L(I,'n - i'))
