# A converted Boolean of literals computes

`close()` computes an integer converted from a Boolean when the guard compares
literals, written plainly or negated. No fact and no search is needed. When the
selected arm is itself a Boolean, a fact about that arm still decides the claim.

```click
theorem converted_booleans() {
    ensures ((if 1u8 == 0u8 { false } else { true }) as int32) == 1 by { close(); }
    ensures ((if 0u8 == 0u8 { false } else { true }) as int32) == 0 by { close(); }
    ensures ((if 1u8 == 0u8 { false } else { true }) as int64) == (1 as int64) by { close(); }
    ensures ((if 1u8 == 0u8 { false } else { true }) as uint64) == (1 as uint64) by { close(); }
    ensures 1 <= ((if 1u8 == 0u8 { false } else { true }) as int32) by { close(); }
}

theorem selected_boolean_arm(a: Bool, b: Bool) {
    requires b;
    ensures ((if 1u8 == 0u8 { a } else { b }) as int32) == 1 by { close(); }
}
```

```expect
pass
```
