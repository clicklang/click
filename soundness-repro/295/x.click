verifying "x.c";
abstract resource stash();
resource box(q: int32*) { owns *q; }
extern void hide(int32* y) { consumes *y; produces stash(); ensures *y == old(*y); }
extern void give(int32** p, int32* y) {
    consumes stash();
    owns *p;
    produces box(*p);
    ensures *p == y;
    ensures *y == 9;
}
extern void back(int32* y) { consumes box(y); produces *y; ensures *y == old(*y); }
int32 f() { ensures result == 2; }
