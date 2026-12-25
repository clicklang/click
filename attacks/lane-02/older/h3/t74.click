theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires 2 <= y;
    requires y <= 5;
    ensures truncating_quotient(x, y) >= 2 by { deduce(5 <= x, x <= 5, 2 <= y, y <= 5); }
}
