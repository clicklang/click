verifying "t.c";
resource bx(b: struct box*) { owns b->p; owns *b->p; fact *b->p == 5; }
void mk(struct box* b, int32* a) { consumes b->p; consumes *a; produces bx(b); } by { step(); step(); fold(bx(b)); step_until(function.exit); close(); }
int32 use(struct box* b, int32* a) { consumes b->p; consumes *a; produces bx(b); ensures result == 5; } by { step(); observe(bx(b)); step_until(function.exit); close(); }
