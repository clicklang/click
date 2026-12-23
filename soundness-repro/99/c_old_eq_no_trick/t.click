verifying "t.c";
function val(p: struct s*) -> int32 { p->x }
void f(struct s* p) { owns *p; ensures old(val(p)) == val(p); } by { step_until(function.exit); close(); }
