theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires 0 <= y;
    requires y <= 9;
    ensures x * y <= -1 by { deduce(-9 <= x, x <= 0, 0 <= y, y <= 9); }
}
