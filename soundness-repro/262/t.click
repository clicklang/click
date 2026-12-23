verifying "t.c";
theorem t<T>(p: T*) { ensures address(p + 1) == address(p) + 8u64 by { close(); } }
uint64 f(int32* p) { views p[0..1]; ensures result == 8; } by { apply(t(p)); step_until(function.exit); close(); }
