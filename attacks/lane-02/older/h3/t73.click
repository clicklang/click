theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires 1 <= y;
    requires y <= 3;
    ensures truncating_remainder(x, y) <= 1 by { deduce(5 <= x, x <= 5, 1 <= y, y <= 3); }
}
