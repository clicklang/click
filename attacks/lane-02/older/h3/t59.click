theorem t(x: Integer, y: Integer) {
    requires 3 <= x;
    requires x <= 9;
    requires -4 <= y;
    requires y <= -4;
    ensures truncating_remainder(x, y) <= 2 by { deduce(3 <= x, x <= 9, -4 <= y, y <= -4); }
}
