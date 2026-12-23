int main(void) { int32 a[4]; a[0] = a[1] = 0; if (f(a) == 7) printf("seven\n"); printf("claim: no unwritten read\n"); return 0; }
