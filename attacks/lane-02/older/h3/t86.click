theorem t(x: Integer, y: Integer) {
    requires -7 <= x;
    requires x <= -3;
    requires -3 <= y;
    requires y <= 7;
    ensures x * y >= -48 by { deduce(-7 <= x, x <= -3, -3 <= y, y <= 7); }
}
