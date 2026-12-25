theorem t(x: Integer, y: Integer) {
    requires 0 <= x;
    requires x <= 9;
    requires -3 <= y;
    requires y <= -1;
    ensures truncating_quotient(x, y) >= -8 by { deduce(0 <= x, x <= 9, -3 <= y, y <= -1); }
}
