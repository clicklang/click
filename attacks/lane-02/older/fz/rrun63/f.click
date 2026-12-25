verifying "f.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource L1(q: int32*, z1: int32*) { owns *z1; owns v(q); }
resource L2(q: int32*, z1: int32*) { views L1(q, z1); }
resource L3(q: int32*, z1: int32*) { owns L2(q, z1); }
int get0o(int *q) { owns v(q);  ensures result == 42; } by { observe(v(q)); step(); close(); }
void up02c(int *q, int *z1) { consumes v(q); consumes *z1; produces L2(q, z1); } by { fold(L1(q, z1)); fold(L2(q, z1)); step_until(function.exit); close(); }
int get2o(int *q, int *z1) { owns L2(q, z1);  ensures result == 42; } by { observe(L2(q, z1)); observe(L1(q, z1)); observe(v(q)); step(); close(); }
int run(int *q, int *z1) { requires separate(memory(q[0..1]), memory(z1[0..1])); consumes *q; consumes *z1; ensures result == 42; } by { step_until(statement(2).entry); fold(v(q)); step_until(function.exit); close(); }
