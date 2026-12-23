theorem t(x: uint32) {
    requires exists(k: uint32) { (if x == x { k } else { 2u32 }) == 1u32 };
    ensures exists(k: uint32) { k == 1u32 } by {
        let w = obtain(exists(k: uint32) { (if x == x { k } else { 2u32 }) == 1u32 });
        witness(1u32); close();
    }
}
