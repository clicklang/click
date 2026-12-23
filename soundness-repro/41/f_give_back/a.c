void take(int *o);
int *get(void);
void put(int *p);
void f2(void) { int *p = get(); *p = 9; put(p); }
void f(int *o) { take(o); f2(); }
