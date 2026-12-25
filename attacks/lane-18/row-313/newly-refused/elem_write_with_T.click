verifying "elem_write_with_T.c";
resource buffer(b: struct buf*) { field tag: int32; owns b->len; owns b->data; owns (b->data)[0..b->len]; fact 0 <= b->len; }
void f(struct buf* b, int32* y) { owns v: buffer(b); requires b->len == 2; requires separate(v, memory(*y)); ensures separate(v, memory(*y)); } by { with(v) { step(); } step_until(function.exit); close(); }
