theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires -3 <= y;
    requires y <= 7;
    ensures x * y <= 34 by { deduce(5 <= x, x <= 5, -3 <= y, y <= 7); }
}
