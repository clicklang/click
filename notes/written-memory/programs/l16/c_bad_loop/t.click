verifying "t.c";
resource raw(b: struct box*) { owns *b; owns uninitialized(b->d[0..1]); }
resource plain(b: struct box*) { owns *b; owns b->d[0..1]; }
extern void make(struct box* b) { consumes *b; produces raw(b); }
int32 rd(struct box* b) { views plain(b); ensures 0 == 0; }
void f(struct box* b) { owns plain(b); } by { step(); step(); loop l { decreases 2 - to_integer(i); invariant 0 <= i and i <= 2; owns plain(b); initialize by close(); maintain by { unfold(plain(b)); step(); step(); close(); } } step_until(function.exit); close(); }
