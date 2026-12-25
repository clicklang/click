theorem t(x: Integer, y: Integer) {
    requires 3 <= x;
    requires x <= 9;
    requires 1 <= y;
    requires y <= 3;
    ensures truncating_remainder(x, y) >= 1 by { deduce(3 <= x, x <= 9, 1 <= y, y <= 3); }
}
