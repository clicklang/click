theorem t(x: Integer, y: Integer) {
    requires -3 <= x;
    requires x <= 7;
    requires -3 <= y;
    requires y <= 7;
    ensures x * y >= -20 by { deduce(-3 <= x, x <= 7, -3 <= y, y <= 7); }
}
