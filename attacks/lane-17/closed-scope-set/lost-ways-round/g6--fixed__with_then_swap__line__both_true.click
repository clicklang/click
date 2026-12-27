import click::separation;
verifying "g6--fixed__with_then_swap__line__both_true.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
owns R(n);
owns R(m);
owns *q;
requires separate(R(n), memory(*z));
ensures separate(R(n), memory(*z));
requires separate(R(m), memory(*z));
ensures separate(R(m), memory(*z));
} by {
with (R(n)) { with (R(m)) { step(); have m->data == old(m->data) by { close(); } } }
with (R(n)) {
with (R(m)) {
step();
step();
step();
step();
}
}
have n->data == old(m->data) by { close(); } have contains(memory(*n) * memory(n->data[0..4]), R(n)) by { close(); } have separate(memory(*n) * memory(n->data[0..4]), memory(*z)) by { apply(separation::separate_star(memory(*n), memory(n->data[0..4]), memory(*z))); close(); } have contains(memory(*z), memory(*z)) by { apply(separation::contains_refl(memory(*z))); close(); } have separate(R(n), memory(*z)) by { apply(separation::separate_restrict(memory(*n) * memory(n->data[0..4]), memory(*z), R(n), memory(*z))); close(); } have contains(memory(*m) * memory(m->data[0..4]), R(m)) by { close(); } have separate(memory(*m) * memory(m->data[0..4]), memory(*z)) by { apply(separation::separate_star(memory(*m), memory(m->data[0..4]), memory(*z))); close(); } have contains(memory(*z), memory(*z)) by { apply(separation::contains_refl(memory(*z))); close(); } have separate(R(m), memory(*z)) by { apply(separation::separate_restrict(memory(*m) * memory(m->data[0..4]), memory(*z), R(m), memory(*z))); close(); } step_until(function.exit);
close();
}
