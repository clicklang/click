theorem t(x: Integer, y: Integer) {
    requires 3 <= x;
    requires x <= 9;
    requires -7 <= y;
    requires y <= -3;
    ensures x * y <= -10 by { deduce(3 <= x, x <= 9, -7 <= y, y <= -3); }
}
