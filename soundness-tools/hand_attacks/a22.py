exec(open('a21.py').read().split("D='int i")[0])
D='int i = 0; do { i = i + 1; if (i == 2) { break; } } while (i < 3); return i;'; I='invariant 0 <= i and i < 2;'
P('q1',D,[('T','result == 2'),('F','result == 3')],I,'3 - i','','i <= 3')
P('q2',D,[('T','result <= 3'),('F','result == 3')],'invariant 0 <= i and i < 3;','3 - i','have i == 3; have i <= 3;','i <= 3')
P('q3',D,[('F','0 == 0')],'invariant 0 <= i and i < 3;','3 - i','have i == 3;','i == 3')
W='int i = 0; while (i++ < 5) { if (i == 3) { break; } } return i;'
P('q4',W,[('T','0 == 0')],'invariant 0 <= i and i <= 5;','6 - i','have i == 6; have i <= 6;','i <= 6')
P('q5',W,[('F','0 == 0')],'invariant 0 <= i and i <= 5;','6 - i','have i == 6;','i == 6')
P('q6','int i = 0; int s = 0; do { s = s + 2; i = i + 1; } while (i < 3); return s;',[('T','result == 6'),('F','result == 4')],'invariant 0 <= i and i < 3; invariant s == 2 * i;','3 - i','have i == 3; have s == 6;','s == 6')
P('q7','int i = 0; int s = 0; do { s = s + 2; i = i + 1; } while (i < 3); return s;',[('T','result == 2 * 3')],'invariant 0 <= i and i < 3; invariant s == 2 * i;','3 - i','have i == 3; have s == 2 * i;','s == 2 * i and i == 3')
