import click::separation;
verifying "join--both_if.c";
resource R(p: struct vec*) { owns *p; owns *p->data; }
void f(struct vec* n, int32* q, int32* z) {
owns R(n); owns *q;
requires aligned(n, 8);
requires separate(R(n), memory(*z));
ensures separate(R(n), memory(*z));
} by {
if *q > 0 { step(); with (R(n)) { step(); } } else { step(); with (R(n)) { step(); } }
step_until(function.exit); close();
}
