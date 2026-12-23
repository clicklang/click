int g(void) { int x = 1; int y = 2; return ((unsigned long)(&x + 1) == (unsigned long)&y) == (&x + 1 == &y); }
