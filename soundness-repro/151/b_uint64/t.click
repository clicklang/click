verifying "t.c";
predicate P(a: uint64) { (a as (int32 *))[0] == 7 }
void w(int32* p) { owns p[0..1]; requires P(p as uint64); ensures P(p as uint64); ensures p[0] == 1; }
