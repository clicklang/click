int g;
int f(void) { g = 1; { int g = 7; g = 8; } return g; }
