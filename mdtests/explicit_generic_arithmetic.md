# An explicit parameter supplies the domain of a calculation

```click
import "explicit_generic_arithmetic_module.click";

function identity<T>(x: T) -> T { x }

theorem literals() {
    ensures true by {
        apply(reflexive<uint8>(255));
        apply(reflexive<int8>(-128));
        apply(reflexive<Integer>(18446744073709551616));
        close();
    }
}

theorem boundary(x: uint32, a: uint8) {
    requires x == 4294967295u32;
    requires a == 255;
    ensures identity<uint32>(x + 1) == 0u32 by {
        reveal(identity<uint32>(x + 1));
        close();
    }
    ensures x < identity<Integer>(x + 1) by {
        reveal(identity<Integer>(x + 1));
        close();
    }
    ensures identity<uint8>(255 + 1) == 0 by {
        reveal(identity<uint8>(255 + 1));
        close();
    }
    ensures type_of(identity<uint8>(if a == 255 { a + 1 } else { 1 })) == type(uint8);
    ensures type_of(identity<int8>(-128)) == type(int8);
    ensures type_of(identity<Integer>(18446744073709551616)) == type(Integer);
    ensures type_of(first<uint8>(1 + 2, a)) == type(uint8);
    ensures type_of(first<uint8>(a, 1 + 2)) == type(uint8);
    ensures tag(pack(identity<uint8>(a + 1))) == type(uint8);
}
```

```expect
pass
```
