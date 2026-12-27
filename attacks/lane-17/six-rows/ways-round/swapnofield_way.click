import click::separation;
verifying "s.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..1]; }
resource spare(b: int32**) { owns *b; owns (*b)[0..1]; }
void f(struct vec* n, int32** b, int32* z) {
  owns vec(n); owns spare(b);
  requires separate(vec(n), memory(*z)); requires separate(spare(b), memory(*z));
  ensures separate(vec(n), memory(*z));
} by { step(); have contains(memory(*z), memory(*z)) by { apply(separation::contains_refl(memory(*z))); close(); } have separate(memory(*n), memory(*z)) by { close(); } have separate(memory((*b)[0..1]), memory(*z)) by { close(); } unfold(vec(n)); unfold(spare(b));  step(); step(); step();  fold(vec(n)); fold(spare(b)); have contains(memory(*n) * memory(old(*b)[0..1]), vec(n)) by { close(); } have separate(memory(*n) * memory(old(*b)[0..1]), memory(*z)) by { apply(separation::separate_star(memory(*n), memory(old(*b)[0..1]), memory(*z))); close(); } have separate(vec(n), memory(*z)) by { apply(separation::separate_restrict(memory(*n) * memory(old(*b)[0..1]), memory(*z), vec(n), memory(*z))); close(); } step_until(function.exit); close(); }
