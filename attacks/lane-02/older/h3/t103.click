theorem t(x: Integer, y: Integer) {
    requires 3 <= x;
    requires x <= 9;
    requires 0 <= y;
    requires y <= 9;
    ensures x * y <= 80 by { deduce(3 <= x, x <= 9, 0 <= y, y <= 9); }
}
