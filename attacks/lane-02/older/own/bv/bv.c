struct table { int32* data; int32* used; int32 size; };
struct pt { int32 x; int32 y; };
int32 G = 3;
int32 touch(struct table* a, struct table* b, struct pt v, int32* q, int32 n) { struct pt* w = &v; q[0] = w->x; a->used[0] = 1; return w->y; }
