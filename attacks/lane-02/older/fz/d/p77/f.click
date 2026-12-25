verifying "f.c";
int32 f77(int32 x) {
 requires 0 <= x;
 requires x <= 5;
 ensures result == 1;
}
