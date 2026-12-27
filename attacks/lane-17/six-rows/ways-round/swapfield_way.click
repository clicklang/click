import click::separation;
verifying "s.c";
resource vec(p: struct vec*) { field len: int32; owns *p; owns p->data[0..1]; fact p->len == len; }
resource spare(b: int32**) { owns *b; owns (*b)[0..1]; }
void f(struct vec* n, int32** b, int32* z) {
  owns l: vec(n); owns spare(b);
  requires separate(l, memory(*z)); requires separate(memory(*n), memory(*z)); requires separate(spare(b), memory(*z));
  ensures separate(l, memory(*z));
} by { step(); have contains(memory(*z), memory(*z)) by { apply(separation::contains_refl(memory(*z))); close(); } have separate(memory((*b)[0..1]), memory(*z)) by { close(); } unfold(l); unfold(spare(b));  step(); step(); step();  fold(l); fold(spare(b)); have contains(memory(*n) * memory(old(*b)[0..1]), l) by { close(); } have separate(memory(*n) * memory(old(*b)[0..1]), memory(*z)) by { apply(separation::separate_star(memory(*n), memory(old(*b)[0..1]), memory(*z))); close(); } have separate(l, memory(*z)) by { apply(separation::separate_restrict(memory(*n) * memory(old(*b)[0..1]), memory(*z), l, memory(*z))); close(); } step_until(function.exit); close(); }
