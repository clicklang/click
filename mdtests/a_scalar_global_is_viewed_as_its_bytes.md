# A requirement reads a scalar global through its byte address

`(&count) as (uint8*)` in a contract is a byte view of the global: its
declaration gives the pointee type, whether or not a state binds the global
yet. A debug build used to panic, since the check that a clause elaborates
alike in both places could type `&count` in only one of them.

```c filename=global_bytes.c
int count;
_Bool ready;

int read_count(void) { return count; }

int zero(void) { return 0; }
```

```click
verifying "global_bytes.c";

int32 read_count() {
    views count;
    requires ((&count) as (uint8*))[0] <= 1u8;
    ensures ((&count) as (uint8*))[0] <= 1u8;
    ensures result == old(count);
}

int32 zero() {
    views ready;
    requires ((&ready) as (uint8*))[0] <= 1u8;
    ensures result == 0;
}
```

```expect
pass
```
