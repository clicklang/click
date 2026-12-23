int use(void) { int *q; int a; { a = 5; q = &a; } { int b; b = 9; } return *q; }
