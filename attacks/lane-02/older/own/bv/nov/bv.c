struct table { int32* data; int32* used; int32 size; };
struct pt { int32 x; int32 y; };
int32 G = 3;
int32 touch(struct table* a, struct table* b, int32* q, int32 n) { q[0] = n; a->used[0] = 1; return n; }
