void take(int *p); void give(int *p); void take_two(int *p); void take_cell(int *p); void set2(int *p); int peek(int *p); void use_two(int *p);
int f(int *p, int *q, int n) { int i = 0; while (i < 3) { i = i + 1; if (i == n) { *p = 3; continue; } *p = 2; } return 0; }
