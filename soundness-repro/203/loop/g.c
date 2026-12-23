int g = 1;
int f(void) { int i = 0; while (i < 2) { int h = g; { int g = 5; h = g; } g = h; i = i + 1; } return g; }
