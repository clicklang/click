verifying "f.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource L1(q: int32*) { views v(q); }
resource L2(q: int32*, z2: int32*) { owns *z2; views L1(q); }
void up01vf(int *q) { views v(q) as input; produces L1(q) from input; } by { fold(L1(q)); step_until(function.exit); close(); }
void up12cf(int *q, int *z2) { consumes L1(q) as input; consumes *z2; produces L2(q, z2) from input; } by { fold(L2(q, z2)); step_until(function.exit); close(); }
int get0v(int *q) { views v(q);  ensures result == 42; } by { observe(v(q)); step(); close(); }
int run(int *q, int *z2) { requires separate(memory(q[0..1]), memory(z2[0..1])); consumes *q; consumes *z2; ensures result == 42; } by { step_until(statement(2).entry); fold(v(q)); step_until(function.exit); close(); }
