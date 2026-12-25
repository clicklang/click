theorem t(x: Integer, k: Integer) {
    requires 0 <= x;
    requires 0 <= k;
    ensures truncating_quotient(x + 4 * k, 0 - 4) == truncating_quotient(x, 0 - 4) + k by { deduce(0 <= x, 0 <= k); }
}
