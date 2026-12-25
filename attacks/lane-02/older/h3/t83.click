theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires -4 <= y;
    requires y <= -4;
    ensures truncating_remainder(x, y) <= 0 by { deduce(5 <= x, x <= 5, -4 <= y, y <= -4); }
}
