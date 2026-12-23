int f(void) { int x = 1; int t = x++; int a[2] = { t, x }; return a[1]; }
