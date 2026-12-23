static int x;
int bump(void) { x = 5; return 1; }
int back(void) { x = 1; return 1; }
int f(void) { x = 1; return x + (bump() && back()); }
