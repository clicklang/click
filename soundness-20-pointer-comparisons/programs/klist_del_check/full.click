verifying "t.c";
int32 f(struct list_head* e) { views *e; views *(e->prev); views *(e->next); views (e->prev->next)[0..1]; views (e->next->prev)[0..1]; ensures result == 0 or result == 1; }
