theorem t(x: Integer, y: Integer) {
    requires -7 <= x;
    requires x <= -3;
    requires -4 <= y;
    requires y <= -4;
    ensures truncating_remainder(x, y) >= -2 by { deduce(-7 <= x, x <= -3, -4 <= y, y <= -4); }
}
