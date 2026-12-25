theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires -3 <= y;
    requires y <= -1;
    ensures truncating_quotient(x, y) <= -1 by { deduce(5 <= x, x <= 5, -3 <= y, y <= -1); }
}
