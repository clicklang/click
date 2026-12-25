theorem t(x: Integer, y: Integer) {
    requires -7 <= x;
    requires x <= -3;
    requires -5 <= y;
    requires y <= -2;
    ensures truncating_remainder(x, y) >= -3 by { deduce(-7 <= x, x <= -3, -5 <= y, y <= -2); }
}
