theorem t(x: Integer, y: Integer) {
    requires 3 <= x;
    requires x <= 9;
    requires -3 <= y;
    requires y <= -1;
    ensures truncating_quotient(x, y) <= -1 by { deduce(3 <= x, x <= 9, -3 <= y, y <= -1); }
}
