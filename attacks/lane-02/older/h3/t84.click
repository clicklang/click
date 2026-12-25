theorem t(x: Integer, y: Integer) {
    requires -7 <= x;
    requires x <= -3;
    requires -7 <= y;
    requires y <= -3;
    ensures x * y <= 48 by { deduce(-7 <= x, x <= -3, -7 <= y, y <= -3); }
}
