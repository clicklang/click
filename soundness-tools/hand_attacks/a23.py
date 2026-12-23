exec(open('a21.py').read().split("D='int i")[0])
D='int i = 0; do { i = i + 1; if (i == 2) { break; } } while (i < 3); return i;'; I='invariant 0 <= i and i < 3;'
M='step(); have 1 <= i and i <= 3; have i <= 3; branch { true => { have i <= 3; step(); } false => { have i <= 3; } }'
P('r1',D,[('T','result <= 3'),('F','result == 3')],I,'3 - i','have i == 3; have i <= 3;','i <= 3',M)
P('r2',D,[('F','0 == 0')],I,'3 - i','have i == 3;','i == 3',M)
W='int i = 0; while (i++ < 5) { if (i == 3) { break; } } return i;'
P('r3',W,[('T','result <= 6'),('F','result == 6')],'invariant 0 <= i and i <= 5;','6 - i','have i == 6; have i <= 6;','i <= 6','step(); branch { true => { have i <= 6; step(); } false => { } }')
P('r4','int i = 0; int s = 0; do { s = s + 2; i = i + 1; } while (i < 3); return s;',[('T','result == 6'),('F','result == 4')],'invariant 0 <= i and i < 3; invariant s == 2 * i;','3 - i','have i == 3; have s == 2 * i; have s == 6 by { rewrite(s, 2 * i); rewrite(i, 3); close(); }','s == 6')
