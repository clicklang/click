theorem crash() {
    ensures exists (u: int32) { u == 0 and (0..16).fold(0, |a, k| { a + k * u }) == 0 };
}
