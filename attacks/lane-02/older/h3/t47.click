theorem t(x: Integer, y: Integer) {
    requires 0 <= x;
    requires x <= 9;
    requires -4 <= y;
    requires y <= -4;
    ensures truncating_remainder(x, y) >= 1 by { deduce(0 <= x, x <= 9, -4 <= y, y <= -4); }
}
