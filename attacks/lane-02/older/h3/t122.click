theorem t(n: Integer, d: Integer, b: Integer) {
    requires n < b * d;
    requires 1 <= d;
    ensures truncating_quotient(n, d) < b by { deduce(n < b * d, 1 <= d); }
}
