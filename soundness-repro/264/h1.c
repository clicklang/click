void *take(unsigned long n);
void give(void *p);
int f(void) { char *p = take(24); if (!p) return 1; int r = ((unsigned long)p & 15) == 0; give(p); return r; }
