void free(void *);
int *pick(void);
void get(void);
void eat(int *p);
void drop1(void);
int *run(void) { int *p = pick(); int *q = pick(); return p; }
