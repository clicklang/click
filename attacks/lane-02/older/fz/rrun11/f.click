verifying "f.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource L1(q: int32*, z1: int32*) { owns *z1; views v(q); }
resource L2(q: int32*, z1: int32*, z2: int32*, g: int32) { if g != 0 { owns *z2; views L1(q, z1); } }
resource L3(q: int32*, z1: int32*, z2: int32*, g: int32) { views L2(q, z1, z2, g); }
void up01vf(int *q, int *z1) { views v(q) as input; consumes *z1; produces L1(q, z1) from input; } by { fold(L1(q, z1)); step_until(function.exit); close(); }
void up03cf(int *q, int *z1, int *z2, int g) { consumes v(q) as input; consumes *z1; consumes *z2; produces L3(q, z1, z2, g) from input; requires g != 0; } by { fold(L1(q, z1)); fold(L2(q, z1, z2, g)); fold(L3(q, z1, z2, g)); step_until(function.exit); close(); }
int get3o(int *q, int *z1, int *z2, int g) { owns L3(q, z1, z2, g); requires g != 0; ensures result == 42; } by { observe(L3(q, z1, z2, g)); observe(L2(q, z1, z2, g)); observe(L1(q, z1)); observe(v(q)); step(); close(); }
int run(int *q, int *z1, int *z2, int g) { requires separate(memory(q[0..1]), memory(z1[0..1])); requires separate(memory(q[0..1]), memory(z2[0..1])); requires separate(memory(z1[0..1]), memory(z2[0..1])); consumes *q; consumes *z1; consumes *z2; requires g != 0; ensures result == 42; } by { step_until(statement(3).entry); fold(v(q)); step_until(function.exit); close(); }
