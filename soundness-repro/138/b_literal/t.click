theorem w(n: uint64) { requires n == 18446744073709551615u64; ensures (let x = n; x + 1) == 0 by { close(); } }
