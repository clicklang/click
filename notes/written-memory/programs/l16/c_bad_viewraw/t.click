verifying "t.c";
resource raw(b: struct box*) { owns *b; owns uninitialized(b->d[0..1]); }
resource plain(b: struct box*) { owns *b; owns b->d[0..1]; }
extern void make(struct box* b) { consumes *b; produces raw(b); }
int32 rd(struct box* b) { views plain(b); ensures 0 == 0; }
int32 rv(int32* d) { views d[0..1]; ensures 0 == 0; }
void f(struct box* b) { consumes *b; produces raw(b); } by { step(); step(); step_until(function.exit); close(); }
