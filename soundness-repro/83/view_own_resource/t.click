resource v(p: int32*) { views p[0..1]; fact p[0] == 7; }
resource vo(p: int32*, q: int32*) { views p[0..1]; owns q[0..1]; }
verifying "t.c";
int g(int *p, int *q) { consumes vo(p, q); requires p[0] == 7; ensures result == 7; } by { unfold(vo(p, q)); fold(v(p)); step(); unfold(v(p)); step_until(function.exit); close(); }
int run(int *p, int *q) { requires p == q; consumes p[0..1]; ensures result == 7; } by { step(); fold(vo(p, q)); step_until(function.exit); close(); }
