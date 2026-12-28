# A joined `_Bool` local's byte is not assumed 0 or 1

Both arms leave 2 in `o`. The join gives `o` a fresh value, which must not
say more about the byte than the arms do.

```c filename=join.c
void set(unsigned char *p) { *p = 2; }

int f(int n) {
    _Bool o;
    if (n) { o = 0; set((unsigned char *)&o); }
    else   { o = 1; set((unsigned char *)&o); }
    return 7;
}
```

```click
verifying "join.c";

void set(uint8* p) {
    owns *p;
    ensures *p == 2u8;
}

int32 f(int32 n) {
    ensures false;
} by {
    step();
    branch ensuring {
        fact (&o as (uint8*))[0] == 2u8;
    } {
        true => {
            step();
            step();
        }
        false => {
            step();
            step();
        }
    }
    have false by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `false`
```
