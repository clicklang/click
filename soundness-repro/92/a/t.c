int32 get(int32 *p) { return p[1]; }
int32 mid(int32 *p) { return get(p); }
int32 top(void) { int32 a[2]; int32 r; a[0] = 1; r = mid(a); if (r == 7) { return 1; } return 0; }
