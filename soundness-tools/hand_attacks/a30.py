C='void put(int *p, int v) { *p = v; }\nstatic void h(int *p) { put(p, 8); }\nint f(void) { int z = 3; h(&z); return z; }'
T('hd',C,'void put(int *p, int v) { owns p[0..1]; ensures p[0] == v; }\nint f() { ensures @; }',[('F','result == 3'),('T','result == 8')])
