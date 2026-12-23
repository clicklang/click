static int g;
int check(int *p) { return *p; }
int use(void) { g = 0; g = 7; return check(&g); }
