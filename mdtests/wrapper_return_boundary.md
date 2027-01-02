# A caller can establish separation through a verified wrapper

The wrapper owns no part of the caller's frame. Its caller can discharge
the same goal as for a direct call, even through a second wrapper.

```c filename=wrapped.c
void acquire(int *p);
void relay(int *p) { acquire(p); }
void forward(int *p) { relay(p); }
void receive(int *p) { forward(p); }
```

```click
verifying "wrapped.c";

resource tail(p: int32*) { owns p[1..2]; }
extern void acquire(int32* p) { produces *p; }

void relay(int32* p) { produces *p; } by { step(); step(); close(); }
void forward(int32* p) { produces *p; } by { step(); step(); close(); }

void receive(int32* p) {
    owns tail(p);
    requires separate(memory(*p), tail(p));
    produces *p;
} by {
    step() by { close(); }
    step();
    close();
}
```

```expect
pass
```
