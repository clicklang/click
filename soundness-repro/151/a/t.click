verifying "t.c";
predicate P(q: void*) { (q as (int32 *))[0] == 7 }
void w(int32* p) { owns p[0..1]; requires P(p); ensures P(p); ensures p[0] == 1; }
void caller(int32* p) { owns p[0..1]; ensures 0 == 1; } by { step(); reveal(P(p)); step(); reveal(P(p)); step_until(function.exit); close(); }
