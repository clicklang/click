import "a.click";
verifying "b.c";
int go() { ensures result == 4; } by { apply(sz()); step_until(function.exit); close(); }
