theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires -5 <= y;
    requires y <= -2;
    ensures truncating_remainder(x, y) >= -3 by { deduce(-9 <= x, x <= 0, -5 <= y, y <= -2); }
}
