theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires -4 <= y;
    requires y <= -4;
    ensures truncating_quotient(x, y) <= 2 by { deduce(-9 <= x, x <= 0, -4 <= y, y <= -4); }
}
