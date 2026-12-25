verifying "f.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource L1(q: int32*, z1: int32*) { owns *z1; views v(q); }
resource L2(q: int32*, z1: int32*, z2: int32*) { owns *z2; owns L1(q, z1); }
int get0v(int *q) { views v(q);  ensures result == 42; } by { observe(v(q)); step(); close(); }
void up01o(int *q, int *z1) { owns v(q); consumes *z1; produces L1(q, z1); } by { fold(L1(q, z1)); step_until(function.exit); close(); }
int run(int *q, int *z1, int *z2) { requires separate(memory(q[0..1]), memory(z1[0..1])); requires separate(memory(q[0..1]), memory(z2[0..1])); requires separate(memory(z1[0..1]), memory(z2[0..1])); requires separate(memory(q[0..1]), memory(z1[0..1]) * memory(z2[0..1])); consumes *q; consumes *z1; consumes *z2; ensures result == 42; } by { step_until(statement(3).entry); fold(v(q)); step_until(function.exit); close(); }
