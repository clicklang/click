theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires -5 <= y;
    requires y <= -2;
    ensures truncating_quotient(x, y) >= -1 by { deduce(5 <= x, x <= 5, -5 <= y, y <= -2); }
}
