verifying "10_m3.c";
spec enum Lst { Nil, Cons(int32, Lst), }
resource part(n: struct h*, d: int32*) { field tag: int32; views n->len; owns d[0..n->len]; }
resource out(n: struct h*, d: int32*) { field model: Lst; match model { Lst::Nil => { }, Lst::Cons(x, rest) => { owns c: part(n, d); fact c.tag == x; }, } }
void f(struct h* n, int32* d, int32* y) { owns t: out(n, d); owns *n; requires n->len == 1; requires separate(t, memory(*y)); } by { step(); have separate(t, memory(*y)) by close(); step_until(function.exit); close(); }
