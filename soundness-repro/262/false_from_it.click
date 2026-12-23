theorem t<T>(p: T*) { ensures address(p + 1) == address(p) + 8u64 by { close(); } }
theorem bad(p: int32*) { requires address(p) == 100u64; ensures false by { apply(t(p)); have address(p + 1) == address(p) + 4u64 by { close(); } have 104u64 == 108u64 by { close(); } close(); } }
