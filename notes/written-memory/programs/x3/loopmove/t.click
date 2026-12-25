verifying "t.c";
resource v(o: struct vec*) { owns *o; owns o->data[0..o->len]; owns uninitialized(o->data[o->len..o->cap]); fact 0 <= o->len; fact o->len <= o->cap; fact o->cap <= 1000; fact separate(memory(*o), memory(o->data[0..o->cap])); }
int32 f(struct vec* o) { owns v(o); ensures result == 0; } by { loop l { decreases to_integer(o->cap) - to_integer(o->len); owns v(o); initialize by close(); maintain by { unfold(v(o)); step(); fold(v(o)); close(); } } step(); close(); }
