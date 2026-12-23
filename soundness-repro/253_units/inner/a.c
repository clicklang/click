#ifdef X
int k(void) { return 2; }
#else
int k(void) { return 1; }
#endif
int go(void) { return k(); }
