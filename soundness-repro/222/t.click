verifying "t.c";
int32 g(int32* o, int32 lo, int32 hi) { owns o[lo..hi]; requires lo < hi; ensures result == 1; }
int32 h(int32* o, int32 n) { owns o[-n..0]; owns o[0..n]; requires 0 < n; requires n <= 1000000000; ensures result == 1; }
