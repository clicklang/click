predicate kept(a: int32*, b: int32*) { a[0] == *(b + 0) }
verifying "t.c";
void f(int32* p) { owns p[0..1]; requires p[0] == 1; ensures kept(old(p), p); } by {
  step(); step();
  have kept(old(p), p) by { reveal(kept(old(p), p)); close(); }
  close();
}
