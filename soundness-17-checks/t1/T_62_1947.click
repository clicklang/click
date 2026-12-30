verifying "T_62_1947.c";
extern void setv(int32* z, int32 v) { owns z[0..1]; ensures z[0] == v; }
extern void lose(int32* z) { consumes z[0..1]; }
extern void inval(int32* z) { consumes uninitialized(z[0..1]); produces uninitialized(z[0..1]); }
extern void bump(int32* z, int32 n) { requires 0 <= n; owns z[0..n]; }
extern void keep(int32* z) { consumes z[0..3]; produces z[0..1]; produces z[2..3]; ensures z[0] == old(z[0]); ensures z[2] == old(z[2]); }
extern void split(int32* z, int32 n, int32 i) { requires 0 <= i and i <= n; consumes z[0..n]; produces z[0..i]; produces z[i..n]; }
extern void take(int32* z, int32 n) { requires 0 <= n; consumes z[0..n]; }
extern void part(int32* z, int32 n) { requires 1 <= n; consumes z[0..n]; produces z[1..n]; }
extern int32 look(const int32* z) { views z[0..1]; ensures result == z[0]; }
int32 f(int32* a, int32* d, int32* e, int32 i, int32 j, int32 n) { requires d == a + 2; requires 0 <= i; requires i <= 1; requires 5 <= n; requires n <= 6; consumes a[0..n]; requires a[0] == 10; requires a[1] == 11; requires a[2] == 12; requires a[3] == 13; requires a[4] == 14; ensures result == 11; }
