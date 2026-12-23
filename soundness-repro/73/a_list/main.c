int main(void) { struct node *a = malloc(16), *b = malloc(16); b->next = 0; a->next = b; b = 0; destroy(a); a = 0; printf("claim: whole list freed; see LeakSanitizer\n"); return 0; }
