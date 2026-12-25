void free(void *);
void get(void);
int *pick(void);
void run(int *p) { free(p); get(); }
