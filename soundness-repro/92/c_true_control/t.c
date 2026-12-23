int32 get(int32 *p) { return p[1]; }
int32 mid(int32 *p) { p[1] = 5; return get(p); }
