theorem t(x: Integer, k: Integer) {
    requires 0 <= x + 4 * k;
    ensures truncating_remainder(x + 4 * k, 4) == truncating_remainder(x, 4) by { deduce(0 <= x + 4 * k); }
}
