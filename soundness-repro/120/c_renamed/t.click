spec enum O2 { Z, S(int32, int32), U(uint32), }
theorem a1(u: O2, v: O2) {
    requires u == v;
    ensures forall (x: uint8) { forall (y: uint8) { x == y } } by { intro() { intro() { close(); } } }
}
