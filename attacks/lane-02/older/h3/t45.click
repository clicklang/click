theorem t(x: Integer, y: Integer) {
    requires 0 <= x;
    requires x <= 9;
    requires 3 <= y;
    requires y <= 3;
    ensures truncating_remainder(x, y) <= 1 by { deduce(0 <= x, x <= 9, 3 <= y, y <= 3); }
}
