verifying "m3.c";
spec enum Lst { Nil, Cons(int32, Lst), }
resource part(n: int32*, d: int32*) { field tag: int32; views *n; owns d[0..*n]; }
resource out(n: int32*, d: int32*) { field model: Lst; match model { Lst::Nil => { }, Lst::Cons(x, rest) => { owns c: part(n, d); fact c.tag == x; }, } }
void f(int32* n, int32* d, int32* y) { owns t: out(n, d); owns *n; requires *n == 1; requires separate(t, memory(*y)); } by { step(); have separate(t, memory(*y)) by close(); step_until(function.exit); close(); }
