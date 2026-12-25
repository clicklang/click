theorem t(x: Integer, y: Integer) {
    requires -7 <= x;
    requires x <= -3;
    requires 2 <= y;
    requires y <= 5;
    ensures truncating_remainder(x, y) <= -1 by { deduce(-7 <= x, x <= -3, 2 <= y, y <= 5); }
}
