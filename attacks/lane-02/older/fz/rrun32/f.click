verifying "f.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource L1(q: int32*) { views v(q); }
resource L2(q: int32*) { owns L1(q); }
void up01vf(int *q) { views v(q) as input; produces L1(q) from input; } by { fold(L1(q)); step_until(function.exit); close(); }
void end1(int *q) { consumes L1(q); }
int get1c(int *q) { consumes L1(q);  ensures result == 42; } by { unfold(L1(q)); observe(v(q)); step(); close(); }
int run(int *q) { consumes *q; ensures result == 42; } by { step_until(statement(1).entry); fold(v(q)); step_until(function.exit); close(); }
