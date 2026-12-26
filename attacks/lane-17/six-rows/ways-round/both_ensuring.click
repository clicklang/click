import click::separation;
verifying "both_ensuring.c";
resource R(p: struct vec*) { owns *p; owns *p->data; }
void f(struct vec* n, int32* q, int32* z) {
owns R(n); owns *q;
requires aligned(n, 8);
requires separate(R(n), memory(*z));
ensures separate(R(n), memory(*z));
} by {
branch ensuring { fact separate(R(n), memory(*z)); } { true => { with (R(n)) { step(); } have separate(R(n), memory(*z)) by close(); } false => { with (R(n)) { step(); } have separate(R(n), memory(*z)) by close(); } }
step_until(function.exit); close();
}
