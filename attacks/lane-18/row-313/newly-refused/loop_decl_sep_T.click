verifying "loop_decl_sep_T.c";
resource buffer(b: struct buf*) { field tag: int32; owns b->len; owns b->data; owns (b->data)[0..b->len]; fact 0 <= b->len; }
int32 f(struct buf* b, int32* y, int32 n) { owns v: buffer(b); requires b->len == 1; requires 0 <= n; requires separate(v, memory(*y)); } by { step_until(statement(1).entry); loop { invariant 0 <= i; invariant i <= n; decreases n - i; owns v: buffer(b); invariant b->len == 1; invariant separate(v, memory(*y)); maintain by { with(v) { step(); } step(); close(); } } step_until(function.exit); close(); }
