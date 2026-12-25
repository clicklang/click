theorem t(x: uint32) {
    requires x >= (2147483646 : uint32);
    requires x <= (2147483776 : uint32);
    requires (((x * x : uint32) as uint64) as int8) < (0 : int8);
    ensures ((x * x : uint32) : Integer) != 144 by {
        deduce(x >= (2147483646 : uint32), x <= (2147483776 : uint32), (((x * x : uint32) as uint64) as int8) < (0 : int8));
    }
}
