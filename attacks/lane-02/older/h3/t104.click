theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires -7 <= y;
    requires y <= -3;
    ensures x * y <= 62 by { deduce(-9 <= x, x <= 0, -7 <= y, y <= -3); }
}
