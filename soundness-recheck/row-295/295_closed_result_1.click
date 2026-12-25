verifying "295_closed_result_1.c";
resource stash(q: int32*) { owns *q; }
resource box(q: int32*) { owns *q; }
void hide(int32* y) { consumes *y; produces stash(y); ensures *y == old(*y); } by { fold(stash(y)); step_until(function.exit); close(); }
void give(int32** p, int32* y) { consumes stash(y); owns *p; produces box(*p); ensures *p == y; } by { unfold(stash(y)); step(); step(); fold(box(*p)); step_until(function.exit); close(); }
void back(int32* y) { consumes box(y); produces *y; ensures *y == old(*y); } by { unfold(box(y)); step_until(function.exit); close(); }
int32 f() { ensures result == 1; }
