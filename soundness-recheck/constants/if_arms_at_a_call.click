verifying "if_arms_at_a_call.c";
void f(int32 x, uint32 y, int32 z) {
    requires x == 0;
    requires y == 1u32;
    requires z == -1;
    ensures not ((if x == 1 { y } else { z }) < 0);
}
void g() {
    ensures 0 == 1;
}
