theorem t(x: Integer, y: Integer) {
    requires -9 <= x;
    requires x <= 0;
    requires -3 <= y;
    requires y <= -1;
    ensures truncating_quotient(x, y) <= 9 by { deduce(-9 <= x, x <= 0, -3 <= y, y <= -1); }
}
