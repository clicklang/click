theorem t(n: Integer, d: Integer, b: Integer) {
    requires n <= b * d;
    requires d <= -1;
    ensures truncating_quotient(n, d) <= b by { deduce(n <= b * d, d <= -1); }
}
