theorem t(x: Integer, y: Integer) {
    requires -3 <= x;
    requires x <= 7;
    requires -7 <= y;
    requires y <= -3;
    ensures x * y <= 20 by { deduce(-3 <= x, x <= 7, -7 <= y, y <= -3); }
}
