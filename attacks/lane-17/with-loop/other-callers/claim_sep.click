verifying "claim_sep.c";
resource cell(p: int32*) { owns *p; }
resource cell2(p: int32*) { owns *p; }
resource out(p: int32*) { owns cell(p); }
extern void take(int32* p) { consumes *p; }
extern void take2(int32* p) { consumes cell2(p); }
extern void take_cell(int32* p) { consumes cell(p); }
extern int32 peek(int32* p) { views *p; ensures result == *p; }
extern int32 peek_cell(int32* p) { views cell(p); }
extern void touch(int32* p) { owns *p; }
extern void touch2(int32* p) { owns cell2(p); }
extern void nop() { ensures 0 == 0; }
int32 f(int32* p, int32* q, int32 n) { owns cell(p); owns *q; ensures 0 == 0; } by { with (cell(p)) { step(); have separate(memory(*p), memory(*q)) by close(); } step_until(function.exit); close(); }
