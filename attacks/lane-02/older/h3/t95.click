theorem t(x: Integer, y: Integer) {
    requires -3 <= x;
    requires x <= 7;
    requires 0 <= y;
    requires y <= 9;
    ensures x * y <= 62 by { deduce(-3 <= x, x <= 7, 0 <= y, y <= 9); }
}
