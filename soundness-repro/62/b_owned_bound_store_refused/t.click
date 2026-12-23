resource buf(p: int32*, q: int32*) { owns *q; owns p[0..*q]; }
verifying "t.c";
void grow(int32 *p, int32 *q) {
    requires *q == 1; owns *q; owns p[0..1];
} by { fold(buf(p, q)); step(); unfold(buf(p, q)); step_until(function.exit); close(); }
