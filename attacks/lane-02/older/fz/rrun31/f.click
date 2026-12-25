verifying "f.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource L1(q: int32*) { owns v(q); }
resource L2(q: int32*, z2: int32*) { owns *z2; views L1(q); }
resource L3(q: int32*, z2: int32*, g: int32) { if g != 0 { views L2(q, z2); } }
void up01c(int *q) { consumes v(q); produces L1(q); } by { fold(L1(q)); step_until(function.exit); close(); }
void down10(int *q) { consumes L1(q); produces v(q);  } by { unfold(L1(q)); step_until(function.exit); close(); }
void up12vf(int *q, int *z2) { views L1(q) as input; consumes *z2; produces L2(q, z2) from input; } by { fold(L2(q, z2)); step_until(function.exit); close(); }
void up23vf(int *q, int *z2, int g) { views L2(q, z2) as input; produces L3(q, z2, g) from input; requires g != 0; } by { fold(L3(q, z2, g)); step_until(function.exit); close(); }
int get3v(int *q, int *z2, int g) { views L3(q, z2, g); requires g != 0; ensures result == 42; } by { observe(L3(q, z2, g)); observe(L2(q, z2)); observe(L1(q)); observe(v(q)); step(); close(); }
int run(int *q, int *z2, int g) { requires separate(memory(q[0..1]), memory(z2[0..1])); consumes *q; consumes *z2; requires g != 0; ensures result == 42; } by { step_until(statement(2).entry); fold(v(q)); step_until(function.exit); close(); }
