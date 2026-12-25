theorem t(x: Integer, y: Integer) {
    requires -3 <= x;
    requires x <= 7;
    requires 2 <= y;
    requires y <= 5;
    ensures truncating_remainder(x, y) >= -2 by { deduce(-3 <= x, x <= 7, 2 <= y, y <= 5); }
}
