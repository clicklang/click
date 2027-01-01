verifying "t.c";
int32 f(struct node** h, struct node* t) { owns *h; views *t; views (*h)[0..1]; ensures result == 0 or result == 1; }
