verifying "t.c";
resource v(q: int32*) { owns *q; fact *q == 42; }
resource b(q: int32*) { views v(q); }
resource slot(z: int32*, q: int32*) { owns *z; owns b(q); }
void lend(int32* q) { views v(q) as input; produces b(q) from input; } by { fold(b(q)); step_until(function.exit); close(); }
void wrap(int32* z, int32* q) { consumes *z; consumes b(q); produces slot(z, q); } by { fold(slot(z, q)); step_until(function.exit); close(); }
int32 get(int32* z, int32* q) { consumes slot(z, q); ensures result == 42; } by { unfold(slot(z, q)); unfold(b(q)); observe(v(q)); step(); close(); }
void set(int32* q) { consumes v(q); produces *q; } by { unfold(v(q)); step(); step(); close(); }
int32 run(int32* z, int32* q) { requires separate(memory(q[0..1]), memory(z[0..1])); consumes *z; consumes *q; ensures result == 42; } by { step(); step(); fold(v(q)); step(); step(); step(); step(); step(); close(); }
