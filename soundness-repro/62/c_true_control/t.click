resource buf(p: int32*, q: int32*) { owns *q; owns p[0..*q]; }
verifying "t.c";
void grow(int32 *p, int32 *q) {
    requires *q == 1; owns *q; owns p[0..1]; ensures *q == 1;
} by { fold(buf(p, q)); unfold(buf(p, q)); step_until(function.exit); close(); }
int32 witness(int32 *a, int32 *q) { owns a[0..2]; owns *q; ensures result == 5; }
