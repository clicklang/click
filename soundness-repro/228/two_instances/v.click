verifying "v.c";
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource big(k: int32) { owns r(k); }
resource eq(k: int32) { let p: int32* where 0 == 0; let q: int32* where p == q; owns cell(p); owns cell(q); }
int32 f() { consumes big(0); consumes r(0); produces eq(0); ensures result == 0; } by {
 let { q: a } = unfold(r(0)); have a == a by close();
 unfold(big(0)); let { q: c } = unfold(r(0));
 have a == c by close();
 fold(eq(0)); step(); close();
}
