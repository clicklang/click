theorem t(x: Integer, y: Integer) {
    requires 0 <= x;
    requires x <= 9;
    requires 0 <= y;
    requires y <= 9;
    ensures x * y >= 1 by { deduce(0 <= x, x <= 9, 0 <= y, y <= 9); }
}
