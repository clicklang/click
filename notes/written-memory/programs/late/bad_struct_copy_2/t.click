verifying "t.c";
resource bs(p: struct s*) { if p != 0 { owns uninitialized(*p); } }
int32 g(struct s* q) { owns bs(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(bs(q)); step_until(function.exit); fold(bs(q)); close(); } }
