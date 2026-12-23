int main(void) { int x = 0; int *a = &x; printf("claim: 1; got %d\n", g(&a, &x)); return 0; }
