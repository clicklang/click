void put(int *p); void take(int *p);
void bump(int *p) { take(p); *p = 7; put(p); }
int go(int *p) { *p = 5; put(p); bump(p); take(p); return *p; }
