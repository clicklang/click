verifying "t.c";
int32 f(struct node* s, struct node* q) { views *s; views *q; ensures result == 0 or result == 1; requires s->next == q->next or address(s->next) != address(q->next); }
