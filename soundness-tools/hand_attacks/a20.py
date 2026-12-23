def Lp(inv,dec,ens='',end='step_until(function.exit); close();'): return ' by { step_until(loop(0).entry); loop '+(('ensuring { fact '+ens+'; } ') if ens else '')+'{ '+inv+' decreases '+dec+'; } '+end+' }'
D='int i = 0; do { i = i + 1; } while (i < 3); return i;'
def P(n,c,ens,pf,k='int32 f()',sig='int f(void)'): T(n,sig+' { '+c+' }',k+' { ensures @; }'+pf,ens)
G=[('T','result == 3'),('F','result == 2')]; O=[('T','0 == 0')]
P('e0',D,G,Lp('invariant 0 <= i and i < 3;','3 - i'))
P('e1',D,O,Lp('invariant 0 <= i and i < 3;','3 - i','i == 3'))
P('e2',D,O,Lp('invariant 0 <= i and i < 3;','3 - i','i >= 3'))
P('e3',D,[('F','0 == 0')],Lp('invariant 0 <= i and i < 3;','3 - i','i == 4'))
W='int i = 0; while (i++ < 3) { } return i;'
P('e4',W,[('T','result == 4'),('F','result == 3')],Lp('invariant 0 <= i and i <= 3;','4 - i'))
P('e5',W,O,Lp('invariant 0 <= i and i <= 3;','4 - i','i == 4'))
P('e6',W,O,Lp('invariant 0 <= i and i <= 3;','4 - i','i >= 1'))
W2='int i = 0; int r = 0; while ((r = i) < 3) { i = i + 1; } return r;'
P('e7',W2,[('T','result == 3')],Lp('invariant 0 <= i and i <= 3;','3 - i'))
P('e8',W2,O,Lp('invariant 0 <= i and i <= 3;','3 - i','r == 3'))
P('e9','int i = 0; do { i = i + 1; } while (i < 3); return i;',G,Lp('invariant 0 <= i and i < 3;','3 - i','','have i == 3 by { close(); } step_until(function.exit); close();'))
