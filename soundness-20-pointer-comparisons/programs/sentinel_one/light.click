verifying "t.c";
int32 f(struct node* h, struct node* s) { views *h; ensures result == 0 or result == 1; requires h->next == s or address(h->next) != address(s); }
