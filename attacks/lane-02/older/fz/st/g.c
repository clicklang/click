#include <stdio.h>
int a[8] = { 1, 2, 3, 4, 5, 6, 7, 8 }; unsigned char b[8] = { 1, 2, 3, 4, 5, 6, 7, 8 }; short h[8] = { 1, 2, 3, 4, 5, 6, 7, 8 }; long l[8] = { 1, 2, 3, 4, 5, 6, 7, 8 };
int m[3][2] = { { 1, 2 }, { 3, 4 }, { 5, 6 } }; struct S { char c; int t[4]; long z; }; struct S s = { 9, { 1, 2, 3, 4 }, 7 }; struct S sa[2] = { { 1, { 1, 2, 3, 4 }, 5 }, { 2, { 5, 6, 7, 8 }, 6 } }; enum { K = 3 }; int x; int y;
int *p = 1 ? a + 1 : a;
int main(void) { printf("%d",(int)(*p)); }
