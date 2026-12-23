verifying "t.c";
function val(p: struct s*) -> int32 { p->x }
void f(struct s* p) { owns *p; ensures val(p) == 2; } by {
  step();
  have val(p) == 1 by { reveal(val(p)); close(); }
  step();
  have val(p) == 2 by { reveal(val(p)); close(); }
  step_until(function.exit); close();
}
