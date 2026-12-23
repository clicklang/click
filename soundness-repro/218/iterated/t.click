resource c(d: int32*, o: int32*, n: uint32, lo: int32) {
    owns o[0u32..n];
    forall (k: int32) where lo <= k and k < 0 { if o[k] == 1 { owns d[k..k + 1]; } }
}
verifying "t.c";
void f(int32* d, int32* o) {
    owns o[0u32..8u32];
    owns o[-2..0];
    ensures 1 == 1;
} by {
    step(); step();
    have forall (k: int32) { -2 <= k and k < 0 implies o[k] == 0 } by { intro() { intro() { if k == -2 { close(); } else { have k == -1; close(); } } } }
    fold(c(d, o, 8u32, -2)[..]);
    fold(c(d, o, 8u32, -2));
    step();
    unfold(c(d, o, 8u32, -2));
    unfold(c(d, o, 8u32, -2)[-2]);
    step();
    step_until(function.exit);
    close();
}
int32 g(int32* d, int32* o) { owns o[0u32..8u32]; owns o[-2..0]; owns d[-2..-1]; ensures result == 5; }
