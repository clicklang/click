void take(int *p); void give(int *p); void take_two(int *p); void take_cell(int *p); void set2(int *p); int peek(int *p); void use_two(int *p);
int f(int *p, int *q, int n) { int v = 0; while (n) { v = peek(p); *p = 1; break; } return v; }
