verifying "t.c";
resource un(q: int32*) { owns uninitialized(*q); }
extern void take(int32* q) { owns un(q);  }
int32 f() { ensures result == result; } by { step(); step(); fold(un(&x)); step(); unfold(un(&x)); step(); close(); }
