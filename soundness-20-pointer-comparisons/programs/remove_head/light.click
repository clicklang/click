verifying "t.c";
int32 f(struct node** h, struct node* t) { owns *h; views *t; ensures result == 0 or result == 1; requires *h == t or address(*h) != address(t); }
