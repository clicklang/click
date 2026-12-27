# A joined `_Bool` local keeps the byte its arms state

`two` writes the byte itself on both arms and states it at the join, so the
byte read after the join is that one. In `one` a single arm writes it, and the
arms state a bound. In `typed` every arm stores a `_Bool`, so the byte is 0 or
1 without a stated fact.

```c filename=join.c
void set2(unsigned char *p) { *p = 2; }
void set1(unsigned char *p) { *p = 1; }
int get(const unsigned char *p) { return *p; }

int two(int n) {
    _Bool o = 0;
    if (n) set2((unsigned char *)&o); else set2((unsigned char *)&o);
    return get((const unsigned char *)&o);
}

int one(int n, _Bool o) {
    if (n) set1((unsigned char *)&o); else o = 0;
    int byte = get((const unsigned char *)&o);
    return byte;
}

int typed(int n) {
    _Bool o;
    if (n) o = 1; else o = 0;
    return get((const unsigned char *)&o);
}
```

```click
verifying "join.c";

void set2(uint8* p) {
    owns *p;
    ensures *p == 2u8;
}

void set1(uint8* p) {
    owns *p;
    ensures *p == 1u8;
}

int32 get(const uint8* p) {
    views *p;
    ensures result == (*p as int32);
}

int32 two(int32 n) {
    ensures result == 2;
} by {
    step();
    step();
    branch ensuring {
        fact (&o as (uint8*))[0] == 2u8;
    } {
        true => {
            step();
        }
        false => {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 one(int32 n, bool o) {
    ensures result <= 1;
} by {
    branch ensuring {
        fact (&o as (uint8*))[0] <= 1u8;
    } {
        true => {
            step();
            have (&o as (uint8*))[0] <= 1u8 by close();
        }
        false => {
            step();
        }
    }
    step_until(function.exit);
    close();
}

int32 typed(int32 n) {
    ensures result <= 1;
} by {
    step();
    branch {
        true => {
            step();
        }
        false => {
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
