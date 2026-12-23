verifying "t.c";
int32 cp(int32** p) { views p[0..1]; ensures p[0] != 0 implies result == 1; ensures p[0] == 0 implies result == 0; }
int32 f() { ensures result == 1; }
