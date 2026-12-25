int g[4];
void mess(int *p);
int f(void) { mess(g); return g[0]; }
