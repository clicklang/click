# Inference keeps program names separate from specification binders

```c filename=names.c
uint32 inc(uint32 x) { uint32 count = x; return count + 1; }
int32 one(uint32 result) { return 1; }
int32 set_seven(int32* v) { return 7; }
```

```click
verifying "names.c";

function identity<T>(value: T) -> T { value }
function first<T>(x: T, y: T) -> T { x }

uint32 inc(uint32 x) {
    ensures type_of(let x: uint8 = 0; first(x + 1, x)) == type(uint8);
    ensures type_of(let x: uint8 = 0; first(program::x + 1, program::x)) == type(uint32);
    ensures (let x: uint8 = 0; program::x) == x;
    ensures (let x: uint8 = 0; first(program::x + 1, program::x)) == first(x + 1, x);
    ensures result == to_integer(old(x + 1));
} by {
    step();
    have type_of(first(count + 1, x)) == type(uint32);
    have type_of(first(x + 1, count)) == type(uint32);
    step();
}

int32 set_seven(int32* v) {
    ensures result == 7;
    ensures tag(pack(let v: uint8 = 7; first(v + 1, v))) == type(uint8);
    ensures (let v: uint8 = 0; (v - 1 : uint8)) == 255u8;
    ensures (let v: uint8 = 255; (1 + v : uint8)) == 0u8;
    ensures type_of(let v: uint8 = 7; program::v + 1) == type(int32*);
}

int32 one(uint32 result) {
    requires program::result == 42u32;
    ensures type_of(program::result) == type(uint32);
    ensures type_of(result) == type(int32);
    ensures type_of(first(program::result + 1, program::result)) == type(uint32);
    ensures type_of(first(result + 1, result)) == type(int32);
    ensures tag(pack(first(program::result + 1, program::result))) == type(uint32);
    ensures first(program::result + 1, identity(program::result)) == 43u32 by {
        step();
        reveal(first(program::result + 1, identity(program::result)));
        close();
    }
    ensures first(program::result + 1, let input = program::result; input) == 43u32 by {
        step();
        reveal(first(program::result + 1, let input = program::result; input));
        close();
    }
    ensures first(result + 1, result) == 2 by {
        step();
        reveal(first(result + 1, result));
        close();
    }
}
```

```expect
pass
```
