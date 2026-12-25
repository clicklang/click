verifying "f.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource L1(q: int32*) { owns v(q); }
resource L2(q: int32*, z2: int32*) { owns *z2; owns L1(q); }
void up02c(int *q, int *z2) { consumes v(q); consumes *z2; produces L2(q, z2); } by { fold(L1(q)); fold(L2(q, z2)); step_until(function.exit); close(); }
int get2c(int *q, int *z2) { consumes L2(q, z2);  ensures result == 42; } by { unfold(L2(q, z2)); unfold(L1(q)); unfold(v(q)); step(); close(); }
int get2v(int *q, int *z2) { views L2(q, z2);  ensures result == 42; } by { observe(L2(q, z2)); observe(L1(q)); observe(v(q)); step(); close(); }
int run(int *q, int *z2) { requires separate(memory(q[0..1]), memory(z2[0..1])); consumes *q; consumes *z2; ensures result == 42; } by { step_until(statement(2).entry); fold(v(q)); step_until(statement(2).entry); unfold(v(q)); step_until(statement(3).entry); unfold(v(q)); step_until(function.exit); close(); }
