theorem t(x: Integer, y: Integer) {
    requires 0 <= x;
    requires x <= 9;
    requires -5 <= y;
    requires y <= -2;
    ensures truncating_quotient(x, y) <= 0 by { deduce(0 <= x, x <= 9, -5 <= y, y <= -2); }
}
