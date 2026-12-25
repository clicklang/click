theorem t(a: Integer, b: Integer, k: Integer) {
    requires a <= b;
    requires k <= 1;
    ensures b * k <= a * k by { deduce(a <= b, k <= 1); }
}
