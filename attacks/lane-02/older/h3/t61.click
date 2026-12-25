theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires 1 <= y;
    requires y <= 3;
    ensures truncating_remainder(x, y) <= -1 by { deduce(-9 <= x, x <= 0, 1 <= y, y <= 3); }
}
