verifying "326_member_cast_bound.c";
int32 f(struct s* q, int32 i) { requires defined(&q->a) and i == 9; ensures defined((&q->a as (int8*)) + i); }
