int main(void) { int32 *p = malloc(4); *p = 1; drop(p); p = 0; printf("claim: cell consumed; see LeakSanitizer\n"); return 0; }
