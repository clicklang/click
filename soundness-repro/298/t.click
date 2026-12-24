import click::separation;
verifying "t.c";
resource pr(p: int32*, q: int32*) { owns *p; owns *q; }
theorem ne(a: int32*, b: int32*) { requires separate(memory(*a), memory(*b)); ensures a != b; }
void two(int32* s, int32* r) { views pr(s, r); ensures separate(memory(*s), memory(*r)); } by { observe(pr(s, r)); step_until(function.exit); close(); }
int32 run(int32* d) { owns *d; ensures result == 5; } by { step(); apply(ne(d, d)); step(); close(); }
