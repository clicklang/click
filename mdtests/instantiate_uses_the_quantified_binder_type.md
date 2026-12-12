# Instantiation takes the type of each universal binder

```c filename=echo_byte.c
uint8 echo_byte(uint8 value) { return value; }
```

```click checked-only
verifying "echo_byte.c";

spec enum Side { Left, Right, Byte(uint8), Count(Integer) }
function pick(side: Side, n: uint8) -> uint8 { n }
function wide(n: Integer) -> Integer { n }

theorem specialize(side: Side, n: uint8) {
    requires forall (s: Side, k: uint8) { pick(s, k) == k };
    ensures pick(side, n) == n by {
        instantiate(forall (s: Side, k: uint8) { pick(s, k) == k }, side, n);
        close();
    }
}

theorem specialize_constructor(count: Integer, n: uint8) {
    requires forall (s: Side) { pick(s, n) == n };
    ensures pick(Side::Count(count), n) == n by {
        instantiate(forall (s: Side) { pick(s, n) == n }, Side::Count(count));
        close();
    }
}

theorem specialize_wide(n: int128) {
    requires forall (k: int128) { wide(to_integer(k)) == to_integer(k) };
    ensures wide(to_integer(n)) == to_integer(n) by {
        instantiate(forall (k: int128) { wide(to_integer(k)) == to_integer(k) }, n);
        close();
    }
}

uint8 echo_byte(uint8 value) {
    requires forall (s: Side, k: uint8) { pick(s, k) == k };
    ensures pick(Side::Byte(result), result) == result;
} by {
    step();
    instantiate(forall (s: Side, k: uint8) { pick(s, k) == k }, Side::Byte(result), result);
    close();
}

termination by {
    check_termination_local("echo_byte");
    check_termination_component("echo_byte", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
