verifying "nested_child_F.c";
resource part(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { field o: int32; owns c: part(n, d); fact c.tag == o; }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; }
by { let { c: c } = unfold(v); have separate(c, memory(*slot)) by close(); unfold(c); step(); let c = fold(part(n, d), { tag: 0 }); have separate(c, memory(*slot)) by close(); let v = fold(vec(n, d), { o: 0, c: c }); step_until(function.exit); close(); }