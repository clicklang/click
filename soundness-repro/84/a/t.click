theorem t(x: uint32) {
    requires exists(k: uint32) { (if (exists(j: uint32) { j == x }) { 1u32 } else { 2u32 }) == 1u32 };
    ensures false by {
        let w = obtain(exists(k: uint32) { (if (exists(j: uint32) { j == x }) { 1u32 } else { 2u32 }) == 1u32 });
        close();
    }
}
