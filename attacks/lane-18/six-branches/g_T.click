verifying "g_T.c" as file;
resource guarded() { owns file::s; }
extern void unlock() { consumes guarded(); }
extern void lock() { produces guarded(); }
int32 f(int32 n) { owns guarded(); owns file::t; } by {
  branch ensuring { owns guarded(); owns file::t; } { true => { step(); step(); } false => { step(); } }
  unfold(guarded()); step_until(function.exit); fold(guarded()); close(); }
