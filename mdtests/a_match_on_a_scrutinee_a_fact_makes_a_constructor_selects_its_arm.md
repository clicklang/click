# A match on a scrutinee a fact makes a constructor selects its arm

Only the premise says `p` is `Full(x)`; no step rewrites `p`. The
equality graph joins the match with its taken arm once the scrutinee's
class holds a constructor. The proof replays without search.

```click checked-only
spec enum IntegerPacket { Empty, Full(Integer) }

theorem fact_selected(p: IntegerPacket, x: Integer) {
    requires p == IntegerPacket::Full(x);
    ensures (match p {
        IntegerPacket::Empty => to_integer(0),
        IntegerPacket::Full(n) => n + 1,
    }) == x + 1
    by { close(); }
}

termination by { check_termination_callbacks(); close(); }
```

```expect
pass
```
