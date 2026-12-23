int use(int c) { int *q; int z; z = 5; q = &z; if (c) { int a; a = 5; q = &a; } return *q; }
