void take(int *d); void refill(int *d);
int top(int *s) { int a; take(s); a = *s; refill(s); return a - a; }
