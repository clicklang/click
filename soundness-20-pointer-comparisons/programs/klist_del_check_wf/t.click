verifying "t.c";
int32 f(struct list_head* e) { views *e; views *(e->prev); views *(e->next); requires e->prev->next == e; requires e->next->prev == e; ensures result == 1; }
