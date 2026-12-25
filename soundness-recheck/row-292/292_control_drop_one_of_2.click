verifying "292_control_drop_one_of_2.c";
abstract resource t(k: int32);
resource r(k: int32) { owns t(k); }
int32 f() { consumes 2 of r(0); produces r(0); ensures result == 1; }
