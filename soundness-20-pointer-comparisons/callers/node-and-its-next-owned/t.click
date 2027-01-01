verifying "t.c";
int32 eq(struct n* p, struct n* q) { requires p == q or address(p) != address(q); ensures result == 0 or result == 1; }
int32 f(struct n* a) { owns *a; requires a->next != 0; owns *(a->next); ensures result == 0 or result == 1; }
