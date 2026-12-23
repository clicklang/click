verifying "t.c";
authorized resource slot(pool: int32*) {}
function total(pool: int32*) -> int32 { count(slot(pool)) }
void issue(int32* pool) { owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); requires count(slot(pool)) == 0; produces slot(pool); ensures 0 == 1; }
by { step_until(function.exit);
  have total(pool) == 0 by { reveal(total(pool)); close(); }
  create(slot(pool));
  have total(pool) == 1 by { reveal(total(pool)); close(); }
  have 0 == 1 by { close(); }
  close(); }
