theorem t(x: Integer, y: Integer) {
    requires -7 <= x;
    requires x <= -3;
    requires 0 <= y;
    requires y <= 9;
    ensures x * y >= -62 by { deduce(-7 <= x, x <= -3, 0 <= y, y <= 9); }
}
