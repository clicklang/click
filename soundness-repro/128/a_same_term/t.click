verifying "t.c";
authorized resource slot(pool: int32*) {}
function total(pool: int32*) -> int32 { count(slot(pool)) }
void issue(int32* pool) { owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); produces slot(pool);
  ensures total(pool) == old(total(pool));
  ensures count(slot(pool)) == old(count(slot(pool))) + 1; }
by { step_until(function.exit); create(slot(pool)); close(); }
