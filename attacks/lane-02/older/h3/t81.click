theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires 3 <= y;
    requires y <= 3;
    ensures truncating_remainder(x, y) <= 2 by { deduce(5 <= x, x <= 5, 3 <= y, y <= 3); }
}
