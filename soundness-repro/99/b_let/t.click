verifying "t.c";
function val(p: int32*) -> int32 { let q = p + 0; q[0] }
void f(int32* p) { owns p[0..1]; ensures 0 == 1; } by {
  step();
  have val(p) == 1 by { reveal(val(p)); close(); }
  step();
  have at(statement(0).exit, val(p)) == 2 by { reveal(val(at(statement(0).exit, p))); close(); }
  have at(statement(0).exit, val(p)) == 1 by { close(); }
  step_until(function.exit); close();
}
