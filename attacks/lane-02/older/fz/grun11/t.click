theorem t(x: uint128, y: uint16) {
    requires to_integer(x) <= 6;
    requires y >= (5 : uint16);
    requires y <= (7 : uint16);
    ensures ((((y as uint16) * 2) + 100 : uint16) : Integer) >= 111 by {
        deduce(to_integer(x) <= 6, y >= (5 : uint16), y <= (7 : uint16));
    }
}
