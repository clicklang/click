void get(void);
void drop1(void);
void may(int *x);
int run(int *x) { get(); may(x); return 0; }
