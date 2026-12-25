verifying "t.c";
resource v(o: struct vec*) { owns *o; owns uninitialized(o->data[0..o->len]); owns o->data[o->len..o->cap]; fact 0 <= o->len; fact o->len <= o->cap; fact o->cap <= 1000; fact separate(memory(*o), memory(o->data[0..o->cap])); }
int32 h(int32* p, int32 n) { requires n > 0; views p[0..n]; ensures result == result; }
int32 g(struct vec* o) { owns v(o); ensures result == result; } by { if o->len <= 0 { step_until(function.exit); close(); } else { step_until(function.exit); close(); } }
