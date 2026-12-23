verifying "t.c";
function val(p: struct s*) -> int32 { p->x }
void f(struct s* p) { owns *p; ensures 0 == 1; } by {
  step();
  have val(p) == 1 by { reveal(val(p)); close(); }
  step();
  have at(statement(0).exit, val(p)) == 2 by { reveal(val(at(statement(0).exit, p))); close(); }
  have at(statement(0).exit, val(p)) == 1 by { close(); }
  step_until(function.exit); close();
}
