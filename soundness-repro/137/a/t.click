predicate kept(a: struct s*, b: struct s*) { a->x == b->x }
verifying "t.c";
void f(struct s* p) { owns *p; requires p->x == 1; ensures kept(old(p), p); } by {
  step(); step();
  have kept(old(p), p) by { reveal(kept(old(p), p)); close(); }
  close();
}
