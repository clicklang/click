theorem t(x: Integer, y: Integer) {
    requires -3 <= x;
    requires x <= 7;
    requires -5 <= y;
    requires y <= -2;
    ensures truncating_remainder(x, y) >= -2 by { deduce(-3 <= x, x <= 7, -5 <= y, y <= -2); }
}
