theorem t(x: Integer, y: Integer) {
    requires -7 <= x;
    requires x <= -3;
    requires 1 <= y;
    requires y <= 3;
    ensures truncating_remainder(x, y) <= -1 by { deduce(-7 <= x, x <= -3, 1 <= y, y <= 3); }
}
