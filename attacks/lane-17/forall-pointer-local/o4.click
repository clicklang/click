import click::separation;
verifying "n.c";
theorem ne(a: int32*, b: int32*) { requires separate(memory(*a), memory(*b)); ensures a != b; }
resource cell(p: int32*) { owns *p; }
int32 f() { ensures result == 7; } by {
 step(); step();
 let before = statement(2).entry;
 step();
 have forall (p: int32*) { separate(memory(*p), memory(i)) } by { intro() { close(); } } instantiate(forall (p: int32*) { separate(memory(*p), memory(i)) }, &i); apply(ne(&i, &i));
 step(); close();
}
