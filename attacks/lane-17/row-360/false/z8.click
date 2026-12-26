verifying "z8.c";
resource one(p: int32*) { owns *p; fact *p == 1; }
resource held(p: int32*) { owns *p; }
void hide(int32* p) { consumes *p; produces held(p); } by { fold(held(p)); step_until(function.exit); close(); }
void two(int32* p) { owns held(p); } by { unfold(held(p)); step(); fold(held(p)); step_until(function.exit); close(); }
void back(int32* p) { consumes held(p); produces *p; ensures *p == 1; } by { unfold(held(p)); step(); step_until(function.exit); close(); }
resource outer(p: int32*) { owns one(p); }
int32 f(int32* s) { owns outer(s); ensures result == 1; } by { step(); with (outer(s)) { unfold(one(s)); step(); step(); observe(outer(s)); observe(one(s)); step(); step(); fold(one(s)); } step_until(function.exit); close(); }
