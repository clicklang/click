exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_open.py').read().split("C='resource cell")[0].replace("d='7639'","d='7639b'"))
SF='step_until(function.exit); close();'
Z='resource z(p: int32*) { owns p[0..1]; fact p[0] == 0; }\n'; ZZ='resource zz(p: int32*) { owns z(p); }\n'
RD='int32 rd(int32* q) { views z(q); ensures result == 0; } by { with(z(q)) { step(); } close(); }\n'
RZ='int32 rd(int32* q) { views zz(q); ensures result == 0; } by { with(zz(q)) { with(z(q)) { step(); } } close(); }\n'
RO='int32 rd(int32* q) { owns z(q); ensures result == 0; } by { with(z(q)) { step(); } close(); }\n'
C1='int rd(int *q) { return q[0]; }\nint f(int *p) { int r; p[0] = 7; r = rd(p); p[0] = 0; return r; }'; C2=C1.replace('f(int *p)','f(int *p, int *q)').replace('rd(p)','rd(q)')
H1='int32 f(int32* p) { owns z(p); ensures result == 0; } by { %s }'; H2='int32 f(int32* p, int32* q) { owns z(p); %s requires p == q; ensures result == 0; } by { %s }'
WB='with(z(p)) { step(); step(); step(); step(); } step(); close();'
w('F_v1',C1,RD+H1%WB,Z); w('F_v1u',C1,RD+H1%'step(); unfold(z(p)); step(); step(); step(); fold(z(p)); step(); close();',Z); w('F_v2',C2,RD+H2%('',WB),Z); w('F_o1',C1,RO+H1%WB,Z); w('F_o2',C2,RO+H2%('',WB),Z)
w('F_vz',C1,RZ+H1%'with(z(p)) { step(); step(); step(); step(); } step(); close();',Z+ZZ); w('F_vzf',C1,RZ+H1%'with(z(p)) { step(); step(); fold(zz(p)); step(); unfold(zz(p)); step(); } step(); close();',Z+ZZ)
w('F_vopenzz',C1,RD+'int32 f(int32* p) { owns zz(p); ensures result == 0; } by { with(zz(p)) { with(z(p)) { step(); step(); step(); step(); } } step(); close(); }',Z+ZZ); w('F_vzopen',C1,RZ+'int32 f(int32* p) { owns zz(p); ensures result == 0; } by { with(zz(p)) { with(z(p)) { step(); step(); step(); step(); } } step(); close(); }',Z+ZZ)
w('F_vviews',C1.replace('p[0] = 7;','').replace('p[0] = 0;',''),RD+'int32 f(int32* p) { views z(p); ensures result == 1; }',Z)
CP='int rd(int *q) { return q[0]; }\nint f(int *p, int *q, int (*h)(int *)) { int r; p[0] = 7; r = h(q); p[0] = 0; return r; }'
w('F_vfp',CP,'contract int32 K(int32* q) { views z(q); ensures result == 0; }\nint32 f(int32* p, int32* q, int32 (*h)(int32*)) { owns z(p); requires p == q; requires K(h); ensures result == 0; } by { %s }'%WB,Z)
# view of outer resource holding the open member in a guarded branch
w('F_vguard',C1.replace('rd(int *q)','rd(int *q, int k)').replace('rd(p)','rd(p, 1)'),'int32 rd(int32* q, int32 k) { views gz(q, k); requires k > 0; ensures result == 0; } by { with(gz(q, k)) { with(z(q)) { step(); } } close(); }\n'+H1%WB,Z+'resource gz(p: int32*, k: int32) { if k > 0 { owns z(p); } }\n')
w('T_v1',C1.replace('p[0] = 7;','p[0] = 0;'),RD+H1%'with(z(p)) { step(); step(); } step(); with(z(p)) { step(); } step(); close();',Z); w('T_vv',C1.replace('p[0] = 7;','').replace('p[0] = 0;',''),RD+'int32 f(int32* p) { views z(p); ensures result == 0; }',Z); w('T_vother',C2,RD+'int32 f(int32* p, int32* q) { owns z(p); views z(q); ensures result == 0; } by { with(z(p)) { step(); step(); step(); step(); } step(); close(); }',Z); w('T_vothero',C2,RD+'int32 f(int32* p, int32* q) { owns z(p); owns z(q); ensures result == 0; } by { with(z(p)) { step(); step(); step(); step(); } step(); close(); }',Z)
w('T_vin',C1.replace('p[0] = 7;','').replace('p[0] = 0;',''),RD+'int32 f(int32* p) { views z(p); ensures result == 0; } by { with(z(p)) { step(); step(); } step(); close(); }',Z)
