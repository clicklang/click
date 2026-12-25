theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires 3 <= y;
    requires y <= 3;
    ensures truncating_quotient(x, y) >= -2 by { deduce(-9 <= x, x <= 0, 3 <= y, y <= 3); }
}
