void take(int *p); void give(int *p); void take_two(int *p); void take_cell(int *p); void set2(int *p); int peek(int *p); void use_two(int *p);
int f(int *p, int *q, int n) { while (1) { *p = 2; take_cell(p); give(p); break; } return 0; }
