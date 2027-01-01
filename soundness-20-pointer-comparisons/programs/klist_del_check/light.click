verifying "t.c";
int32 f(struct list_head* e) { views *e; views *(e->prev); views *(e->next); ensures result == 0 or result == 1; requires e->prev->next == e or address(e->prev->next) != address(e); requires e->next->prev == e or address(e->next->prev) != address(e); }
