verifying "t.c";
int32* take(struct box* s) { owns *s; consumes allocation(s->data, 4); consumes s->data[0..1]; produces allocation(result, 4); produces *result; }
int32 g(struct box* s, int32* held) { owns *s; consumes allocation(s->data, 4); consumes s->data[0..1]; ensures result == 0 or result == 7; }
