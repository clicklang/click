static int h(int x){return x;}
#define h(x) ((x)+1)
#define G h
int f(void){ return G(3); }
