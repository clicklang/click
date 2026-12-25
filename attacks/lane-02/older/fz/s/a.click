verifying "a.c";
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern void dropb(struct bx *p) { consumes *p; }
void swp(int *a, int *b) { owns *a; owns *b; ensures *a == old(*b); ensures *b == old(*a); }
extern void s5(int *a) { owns *a; ensures *a == 5; }
extern void s7(int *a) { owns *a; ensures *a == 7; }
int f( ) {  ensures result == 7; }
