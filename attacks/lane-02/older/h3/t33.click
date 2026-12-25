theorem t(x: Integer, y: Integer) {
    requires -3 <= x;
    requires x <= 7;
    requires 3 <= y;
    requires y <= 3;
    ensures truncating_remainder(x, y) >= -1 by { deduce(-3 <= x, x <= 7, 3 <= y, y <= 3); }
}
