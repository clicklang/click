theorem t(x: Integer, y: Integer) {
    requires 3 <= x;
    requires x <= 9;
    requires -5 <= y;
    requires y <= -2;
    ensures truncating_remainder(x, y) <= 4 by { deduce(3 <= x, x <= 9, -5 <= y, y <= -2); }
}
