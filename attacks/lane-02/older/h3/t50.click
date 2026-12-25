theorem t(x: Integer, y: Integer) {
    requires 3 <= x;
    requires x <= 9;
    requires 2 <= y;
    requires y <= 5;
    ensures truncating_quotient(x, y) >= 1 by { deduce(3 <= x, x <= 9, 2 <= y, y <= 5); }
}
