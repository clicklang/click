theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires -7 <= y;
    requires y <= -3;
    ensures x * y >= -34 by { deduce(5 <= x, x <= 5, -7 <= y, y <= -3); }
}
