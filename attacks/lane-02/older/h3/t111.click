theorem t(x: Integer, y: Integer) {
    requires 5 <= x;
    requires x <= 5;
    requires 0 <= y;
    requires y <= 9;
    ensures x * y <= 44 by { deduce(5 <= x, x <= 5, 0 <= y, y <= 9); }
}
