verifying "f.c";
int32 f95(int32 x) {
 requires 0 <= x;
 requires x <= 5;
 ensures result == 1;
}
