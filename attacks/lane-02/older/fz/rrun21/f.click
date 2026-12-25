verifying "f.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource L1(q: int32*, z1: int32*, g: int32) { if g != 0 { owns *z1; owns v(q); } }
resource L2(q: int32*, z1: int32*, z2: int32*, g: int32) { owns *z2; views L1(q, z1, g); }
void up01c(int *q, int *z1, int g) { consumes v(q); consumes *z1; produces L1(q, z1, g); requires g != 0; } by { fold(L1(q, z1, g)); step_until(function.exit); close(); }
int get1o(int *q, int *z1, int g) { owns L1(q, z1, g); requires g != 0; ensures result == 42; } by { observe(L1(q, z1, g)); observe(v(q)); step(); close(); }
void up12vf(int *q, int *z1, int *z2, int g) { views L1(q, z1, g) as input; consumes *z2; produces L2(q, z1, z2, g) from input; requires g != 0; } by { fold(L2(q, z1, z2, g)); step_until(function.exit); close(); }
int get2v(int *q, int *z1, int *z2, int g) { views L2(q, z1, z2, g); requires g != 0; ensures result == 42; } by { observe(L2(q, z1, z2, g)); observe(L1(q, z1, g)); observe(v(q)); step(); close(); }
void end2(int *q, int *z1, int *z2, int g) { consumes L2(q, z1, z2, g); }
int get1c(int *q, int *z1, int g) { consumes L1(q, z1, g); requires g != 0; ensures result == 42; } by { unfold(L1(q, z1, g)); unfold(v(q)); step(); close(); }
int run(int *q, int *z1, int *z2, int g) { requires separate(memory(q[0..1]), memory(z1[0..1])); requires separate(memory(q[0..1]), memory(z2[0..1])); requires separate(memory(z1[0..1]), memory(z2[0..1])); consumes *q; consumes *z1; consumes *z2; requires g != 0; ensures result == 42; } by { step_until(statement(3).entry); fold(v(q)); step_until(function.exit); close(); }
