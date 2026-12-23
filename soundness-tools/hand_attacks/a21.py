def P(n,c,ens,inv,dec,oth='',ensu='',mt='',ini='',end='step_until(function.exit); close();'):
    T(n,'int f(void) { '+c+' }','int32 f() { ensures @; } by { step_until(loop(0).entry); loop '+(('ensuring { fact '+ensu+'; } ') if ensu else '')+'{ '+inv+' decreases '+dec+'; '+ini+(' otherwise { '+oth+' } ' if oth else '')+(' maintain by { '+mt+' } ' if mt else '')+'} '+end+' }',ens)
D='int i = 0; do { i = i + 1; } while (i < 3); return i;'; I='invariant 0 <= i and i < 3;'
O=[('T','0 == 0')]; G=[('T','result == 3'),('F','result == 2')]
P('o1',D,O,I,'3 - i','have i == 3;','i == 3')
P('o2',D,G,I,'3 - i','have i == 3;')
P('o3',D,G,I,'3 - i','have i == 3 by { close(); }','i == 3')
P('o4',D,[('F','0 == 0')],I,'3 - i','have i == 4;','i == 4')
P('o5',D,[('F','0 == 0')],I,'3 - i','have i == 3;','i == 4')
P('o6',D,G,I,'3 - i','','i == 3','step(); have 1 <= i and i <= 3; if i < 3 { } else { have i == 3; }')
P('o7',D,G,I,'3 - i','','i == 3','step(); have 1 <= i and i <= 3;')
P('o8',D,G,I,'3 - i','','','step(); have 1 <= i and i <= 3;')
W='int i = 0; while (i++ < 3) { } return i;'; J='invariant 0 <= i and i <= 3;'
P('w1',W,[('T','result == 4'),('F','result == 3')],J,'4 - i','have i == 4;')
P('w2',W,[('T','result == 4')],J,'4 - i','have i == 4;','i == 4')
P('w3',W,[('F','0 == 0')],J,'4 - i','have i == 3;','i == 3')
W2='int i = 0; int r = 0; while ((r = i) < 3) { i = i + 1; } return r;'
P('w4',W2,[('T','result == 3'),('F','result == 2')],'invariant 0 <= i and i <= 3;','3 - i','have r == 3;','r == 3')
P('w5',W2,[('T','result == 3')],'invariant 0 <= i and i <= 3;','3 - i','have r == i;','r == i')
