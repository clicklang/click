verifying "t.c";
int32 g(const char *a, const char *b) { requires separate(memory(a[0..3]), memory(b[0..3])); ensures result == 0; }
int32 f() { ensures result == 0; }
