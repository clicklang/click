theorem t(n: Integer, d: Integer, b: Integer) {
    requires n <= b * d;
    requires 0 <= d;
    ensures truncating_quotient(n, d) <= b by { deduce(n <= b * d, 0 <= d); }
}
