typedef unsigned char u8;
void take(u8 *q); void put(u8 *p); void give(u8 *q);
int mid(u8 *q, int n) { take(q); u8 *p = q + 2147483000; p[5] = 1; int i = 0; while (i < n) { put(p); i = i + 1; } int r = p[5]; give(q); return r; }
