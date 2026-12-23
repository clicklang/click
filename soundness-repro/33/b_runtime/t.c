int check(int *p) { return *p; }
int use(void) { int a[1]; a[0] = 0; a[0] = 7; return check(a); }
