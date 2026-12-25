void get(void);
void drop1(void);
void may(int *x);
int run(int *x) { get(); get(); drop1(); may(x); return 0; }
