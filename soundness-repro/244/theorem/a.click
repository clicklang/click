verifying "a.c";
theorem t(q: int32*) { ensures defined(&q[3]) by { close(); } }
int32 f() { ensures result == 7; } by { apply(t(0)); step_until(function.exit); close(); }
