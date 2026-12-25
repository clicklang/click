theorem t(n: Integer, d: Integer, b: Integer) {
    requires b * d <= n;
    requires 1 <= d;
    ensures b <= truncating_quotient(n, d) by { deduce(b * d <= n, 1 <= d); }
}
