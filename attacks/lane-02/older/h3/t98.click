theorem t(x: Integer, y: Integer) {
    requires 0 <= x;
    requires x <= 9;
    requires -3 <= y;
    requires y <= 7;
    ensures x * y <= 62 by { deduce(0 <= x, x <= 9, -3 <= y, y <= 7); }
}
