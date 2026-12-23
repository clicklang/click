spec enum O2 { Z, S(int32, int32), U(uint32), }
theorem a1(x: O2, y: O2) {
    requires x == y;
    ensures forall (x: uint8) { forall (y: uint8) { x == y } } by { intro() { intro() { close(); } } }
}
