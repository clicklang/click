verifying "t.c";
resource v(o: struct vec*) { owns *o; owns o->data[0..o->len]; owns uninitialized(o->data[o->len..o->cap]); fact o->len <= o->cap; fact o->cap <= 1000; fact separate(memory(*o), memory(o->data[0..o->cap])); }
int32 f(struct vec* o, uint32 i) { owns v(o); requires i < o->cap; ensures result == result; } by { unfold(v(o)); step_until(function.exit); fold(v(o)); close(); }
