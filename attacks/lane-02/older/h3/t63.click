theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires 2 <= y;
    requires y <= 5;
    ensures truncating_remainder(x, y) >= -3 by { deduce(-9 <= x, x <= 0, 2 <= y, y <= 5); }
}
