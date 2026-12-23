struct S { int x; };
int check(int *p) { return *p; }
int use(void) { struct S s; s.x = 0; s.x = 7; return check(&s.x); }
