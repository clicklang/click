# Unsigned 128-bit calculations wrap at each operation

```click
function next(x: uint128) -> uint128 { x + 1 }

theorem top_bit() {
    let high: uint128 = 170141183460469231731687303715884105728;
    let max: uint128 = 340282366920938463463374607431768211455;
    ensures (high * 2 : uint128) == 0 by {
        rewrite(high, (170141183460469231731687303715884105728 : uint128));
        close();
    }
    ensures (0 - 1 : uint128) == max;
    ensures (-high : uint128) == high by {
        rewrite(high, (170141183460469231731687303715884105728 : uint128));
        close();
    }
    ensures (max * max : uint128) == 1 by {
        rewrite(max, (340282366920938463463374607431768211455 : uint128));
        close();
    }
    ensures (340282366920938463463374607431768211455 + 1 : uint128) + 1 == 1;
    ensures max + 1 > max;
    ensures next((340282366920938463463374607431768211455 : uint128)) == 0 by {
        reveal(next((340282366920938463463374607431768211455 : uint128)));
        close();
    }
}

theorem same_sum(x: uint128, y: uint128) {
    requires x == y;
    let sum: uint128 = x + 1;
    ensures sum == (y + 1 : uint128) by {
        rewrite(y, x);
        close();
    }
}

theorem residue(x: int128) {
    requires to_integer(x) == -1;
    ensures ((x as uint128) + 1 : uint128) == 0 by {
        rewrite(to_integer(x), -1);
        close();
    }
}
```

```expect
pass
```
