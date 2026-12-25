int gv; void mess(void); int h(int *p) { return *p; } int f(void) { mess(); return h(&gv); }
