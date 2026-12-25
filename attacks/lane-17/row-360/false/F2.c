void take(int *d); void refill(int *d);
void poke(void);
int top(int *s) { int b; take(s); poke(); b = *s; refill(s); return b; }
