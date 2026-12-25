struct table { int32* data; int32* used; int32 size; };
struct pair { struct table* a; struct table* b; };
void touch(struct pair* p) { p->a->used[0] = 1; }
