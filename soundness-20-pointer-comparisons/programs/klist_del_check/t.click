verifying "t.c";
int32 f(struct list_head* e) { views *e; views *(e->prev); views *(e->next); ensures result == 0 or result == 1; }
