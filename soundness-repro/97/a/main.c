int main(void) { struct S s; memset(&s, 0, sizeof s); printf("claim: 0; got %d\n", f(&s)); return 0; }
