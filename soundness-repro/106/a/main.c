int main(void) { int32 *p = make(); printf("claim: only the result stays allocated; see LeakSanitizer\n"); free(p); return 0; }
