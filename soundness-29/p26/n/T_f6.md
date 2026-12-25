# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
int f(unsigned char *p) { int i = 0; int s = 0; while (i < 2) { if (i == 1) { s = p[0]; } p[0] = 1; i = i + 1; } return s; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
resource Cell(p: uint8*) { owns p[0..1]; }
resource Raw(p: uint8*) { owns uninitialized(p[0..1]); }
resource On(p: uint8*, k: int32) { if k == 1 { owns p[0..1]; } }
resource Off(p: uint8*, k: int32) { if k != 1 { owns uninitialized(p[0..1]); } }
resource Two(p: uint8*) { owns Cell(p); owns Cell(p + 1); }
int32 f(uint8* p) { consumes On(p, 0); consumes Off(p, 0);  ensures 0 == 0; } by { step_until(loop(0).entry);  loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns On(p, i); owns Off(p, i);  maintain by { unfold(On(p, i)); unfold(Off(p, i)); if i == 1 { step(); step(); step(); step(); fold(On(p, i)); fold(Off(p, i)); close(); } else { step(); step(); step(); fold(On(p, i)); fold(Off(p, i)); close(); } } }  step_until(function.exit);  close(); }
```
```expect
pass
```
