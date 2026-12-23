void overrun(int *p, int k, int n) { p[-1] = 7; }
int witness(int *q) { q[0] = 5; overrun(q + 1, -1, 1); return q[0]; }
