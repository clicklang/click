theorem t(x: Integer, y: Integer) {
    requires 0 <= x;
    requires x <= 9;
    requires 1 <= y;
    requires y <= 3;
    ensures truncating_remainder(x, y) <= 2 by { deduce(0 <= x, x <= 9, 1 <= y, y <= 3); }
}
