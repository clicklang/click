import click::separation;
verifying "s.c";
resource vec(p: struct vec*) { field len: int32; owns *p; owns p->data[0..1]; fact p->len == len; }
resource spare(b: int32**) { owns *b; owns (*b)[0..1]; }
void f(struct vec* n, int32** b, int32* z) {
  owns l: vec(n); owns spare(b);
  requires separate(l, memory(*z)); requires separate(spare(b), memory(*z));
  ensures separate(l, memory(*z));
} by { step();  unfold(l); unfold(spare(b));  step(); step(); step();  fold(l); fold(spare(b));  step_until(function.exit); close(); }
