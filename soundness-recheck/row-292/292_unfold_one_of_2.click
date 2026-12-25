verifying "292_unfold_one_of_2.c";
abstract resource t(k: int32);
resource r(k: int32) { owns t(k); }
int32 f() { consumes 2 of r(0); produces r(0); produces t(0); ensures result == 1; } by { unfold(r(0)); step(); close(); }
