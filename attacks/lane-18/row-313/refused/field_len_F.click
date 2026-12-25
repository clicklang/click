verifying "field_len_F.c";
resource vec(n: int32*, d: int32*) { field len: int32; owns *n; owns d[0..len]; fact *n == len; }
void f(int32* n, int32* d, int32* slot) { consumes v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); produces *n; produces d[0..2]; }
by { unfold(v); step(); let v = fold(vec(n, d), { len: 2 }); have separate(v, memory(*slot)) by close(); unfold(v); step_until(function.exit); close(); }