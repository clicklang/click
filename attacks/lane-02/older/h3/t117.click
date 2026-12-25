theorem t(a: Integer, b: Integer, k: Integer) {
    requires a <= b;
    ensures a * k <= b * k by { deduce(a <= b); }
}
