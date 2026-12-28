# A conditional in a wide equality raises its arms as written

A 64-bit equality reads no sign: it files both operands at `int64`. A
conditional operand keeps the arms it was written with. A `uint64` variable,
a literal written `3u64`, a call declared `uint64` and a nested conditional
are each spelled as written, not converted to `int64`; spelled at the filing,
`x as int64` or an `int64` literal would lower to a different term, and a
converted arm beside a written one would not join. An unsigned arm keeps
its conversion only beside an arm written signed; an operation or a
conversion at `uint64`, `y & 1u64` or `y as uint64`, is written unsigned,
and a variable the conditional is compared with keeps its name. A literal the conditional
is compared with is spelled as written too: at the filing it would be an
`int64` value beside `uint64` arms.

```click
function wide_step(x: uint64) -> uint64 { x + 1u64 }

theorem variable_arm(flag: Bool, x: uint64) {
    ensures flag implies (if flag { x } else { 3u64 }) == x by {
        intro() { close(); }
    }
}

theorem nested_arm(flag: Bool, x: uint64, y: uint64) {
    ensures flag implies (if flag { if x < y { x } else { y } } else { 3u64 }) ==
        (if x < y { x } else { y }) by {
        intro() { close(); }
    }
}

theorem call_arm(flag: Bool, x: uint64) {
    ensures (not flag) implies (if flag { 3u64 } else { wide_step(x) }) == wide_step(x) by {
        intro() { close(); }
    }
}

theorem literal_operand(z: uint64, y: uint64) {
    ensures (not (~z < y)) implies (if ~z < y { z } else { 3u64 }) == 3u64 by {
        intro() { close(); }
    }
}

theorem converted_sibling(flag: Bool, y: uint32, x: uint64) {
    ensures flag implies (if flag { y as uint64 } else { x }) == (y as uint64) by {
        intro() { close(); }
    }
}

theorem operation_sibling(flag: Bool, x: uint64, y: uint64) {
    ensures flag implies (if flag { x } else { y & 1u64 }) == x by {
        intro() { close(); }
    }
}

theorem signed_sibling(flag: Bool, x: int64) {
    ensures flag implies (if flag { x } else { 3i64 }) == x by {
        intro() { close(); }
    }
}

theorem variable_beside_a_converted_arm(flag: Bool, x: uint64, y: int32) {
    ensures flag implies (if flag { x } else { y as uint64 }) == x by {
        intro() { close(); }
    }
}

theorem variable_beside_an_inverted_arm(flag: Bool, x: uint64, y: uint64) {
    ensures flag implies (if flag { x } else { ~y }) == x by {
        intro() { close(); }
    }
}
```

```expect
pass
```
