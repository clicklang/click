verifying "t.c";
resource v(o: struct vec*) { owns *o; owns o->data[0..o->len]; owns uninitialized(o->data[o->len..o->cap]); fact 0 <= o->len; fact o->len <= o->cap; fact o->cap <= 1000; fact separate(memory(*o), memory(o->data[0..o->cap])); }
int32 f(struct vec* o, int64 i) { owns v(o); requires 0 <= i; requires i < o->len; ensures result == result; } by { unfold(v(o)); step_until(function.exit); fold(v(o)); close(); }
