theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires -3 <= y;
    requires y <= -1;
    ensures truncating_remainder(x, y) <= -1 by { deduce(-9 <= x, x <= 0, -3 <= y, y <= -1); }
}
