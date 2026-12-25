# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
int f(unsigned char *p, int k) { k = 1; return p[0]; }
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
int32 f(uint8* p, int32 k) { consumes On(p, k); consumes Off(p, k); requires k == 0;  ensures 0 == 0; } by { unfold(On(p, k)); unfold(Off(p, k)); step(); fold(On(p, k)); fold(Off(p, k)); unfold(On(p, 1)); unfold(Off(p, 1)); step(); close(); }
```
```expect
pass
```
