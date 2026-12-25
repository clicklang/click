void take(int *d); void refill(int *d);
int top(int *s) { int a; a = *s; take(s); refill(s); a = *s; return a - a; }
