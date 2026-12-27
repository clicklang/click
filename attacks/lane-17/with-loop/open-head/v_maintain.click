verifying "v_maintain.c";
resource cell(p: int32*) { owns *p; }
resource two(p: int32*) { owns *p; fact *p == 2; }
extern void take(int32* p) { consumes *p; }
extern void drop(int32* p) { consumes allocation(p, 4); consumes *p; }
extern int32 peek(int32* p) { views *p; ensures result == *p; }
int32 f(int32* p, int32* q) { owns cell(p); ensures 0 == 0; } by { step(); step(); with (cell(p)) { loop { decreases 3 - i; invariant i <= 3; maintain by { step(); step(take); } } } step_until(function.exit); close(); }
