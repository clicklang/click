verifying "t.c";
resource v(o: struct vec*) { owns *o; owns o->data[0..o->len]; owns uninitialized(o->data[o->len..o->cap]); fact 0 <= o->len; fact o->len <= o->cap; fact o->cap <= 1000; fact separate(memory(*o), memory(o->data[0..o->cap])); }
extern void grow(struct vec* o) { owns v(o); ensures o->cap == old(o->cap); }
int32 f(struct vec* o) { owns v(o); requires o->len < o->cap; ensures result == result; } by { unfold(v(o)); step(); step(); fold(v(o)); step(); unfold(v(o)); step(); fold(v(o)); close(); }
