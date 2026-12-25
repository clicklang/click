theorem undefined(h: int32, x: int32) {
    requires h == 0;
    requires x == 0;
    ensures not defined((0..h).fold(0, |a, k| { a + 1 / x }));
}
theorem wrong() {
    ensures 0 == 1 by {
        apply(undefined(0, 0));
        have defined((0..0).fold(0, |a, k| { a + 1 / 0 })) by { close(); }
        close();
    }
}
