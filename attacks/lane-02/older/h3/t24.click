theorem t(x: Integer, y: Integer) {
    requires -3 <= x;
    requires x <= 7;
    requires 1 <= y;
    requires y <= 3;
    ensures truncating_quotient(x, y) <= 6 by { deduce(-3 <= x, x <= 7, 1 <= y, y <= 3); }
}
