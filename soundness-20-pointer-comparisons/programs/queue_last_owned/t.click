verifying "t.c";
int32 f(struct q* q) { views *q; views *(q->head); views *(q->tail); ensures result == 0 or result == 1; }
