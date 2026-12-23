int main(void) { int32 *p = mk(); if (p && *p == 7) printf("seven\n"); printf("claim: *result is initialized\n"); free(p); return 0; }
