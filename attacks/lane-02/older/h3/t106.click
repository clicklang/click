theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires -3 <= y;
    requires y <= 7;
    ensures x * y <= 26 by { deduce(-9 <= x, x <= 0, -3 <= y, y <= 7); }
}
