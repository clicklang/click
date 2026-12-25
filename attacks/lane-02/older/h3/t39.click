theorem t(x: Integer, y: Integer) {
    requires 0 <= x;
    requires x <= 9;
    requires 2 <= y;
    requires y <= 5;
    ensures truncating_remainder(x, y) >= 1 by { deduce(0 <= x, x <= 9, 2 <= y, y <= 5); }
}
