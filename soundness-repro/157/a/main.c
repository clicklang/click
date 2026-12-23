int main(void) { int v = 0; int r = f(&v); printf("claim: never returns; got %d\n", r); return 0; }
