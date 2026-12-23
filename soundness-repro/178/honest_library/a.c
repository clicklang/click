void park(int *p);
void unpark(int *p);
int top(int *p) { p[0] = 1; park(p); unpark(p); return p[0]; }
