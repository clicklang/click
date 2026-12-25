verifying "t.c";
resource v(o: struct vec*) { owns *o; owns o->data[0..o->len]; owns uninitialized(o->data[o->len..o->cap]); fact 0 <= o->len; fact o->len <= o->cap; fact o->cap <= 1000; fact separate(memory(*o), memory(o->data[0..o->cap])); }
void f(struct vec* o, int32 x) { owns v(o); requires o->len < o->cap; } by { unfold(v(o)); step_until(function.exit); fold(v(o)); close(); }
