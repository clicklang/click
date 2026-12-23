static int g(void){return 1;}
static int k(void){return 2;}
static int h(int (*w)(void)){ return w(); }
int f(void){ return h(k); }
