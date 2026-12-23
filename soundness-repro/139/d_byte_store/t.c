struct s { _Bool b; };
int set(unsigned char *c) { *c = 255; return 0; }
int g(void) { struct s x; x.b = 0; set((unsigned char *)&x.b); return x.b; }
