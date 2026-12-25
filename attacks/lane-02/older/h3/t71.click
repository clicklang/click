theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires -4 <= y;
    requires y <= -4;
    ensures truncating_remainder(x, y) <= -1 by { deduce(-9 <= x, x <= 0, -4 <= y, y <= -4); }
}
