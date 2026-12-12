# A guarded call keeps its write-separation proof

The first two proofs name the same resource bound. Knowing that the call has
no write effect leaves that bound available to the written proof. The third
proof closes separation even when the caller views the guarded field itself.

```c filename=guarded_call_writes_keep_their_obligations.c
struct pair {
    int left;
    int right;
};

void update_left(struct pair *p, int enabled);

int read_with_unknown_guard(struct pair *p, int enabled) {
    update_left(p, enabled);
    return p->right;
}

int read_with_false_guard(struct pair *p, int enabled) {
    update_left(p, enabled);
    return p->right;
}

int read_left_with_false_guard(struct pair *p, int enabled) {
    update_left(p, enabled);
    return p->left;
}
```

```click
resource guarded_left(p: struct pair*, enabled: int32) {
    if enabled != 0 {
        owns p->left;
    }
}

verifying "guarded_call_writes_keep_their_obligations.c";

extern void update_left(struct pair* p, int32 enabled) {
    owns guarded_left(p, enabled);
}

int32 read_with_unknown_guard(struct pair* p, int32 enabled) {
    owns guarded_left(p, enabled);
    views p->right;
    requires separate(memory(p->left), memory(p->right));
    ensures result == old(p->right);
} by {
    step() {
        requires enabled != 0 implies separate(guarded_left(p, enabled), memory(p->right)) by close();
    }
}

int32 read_with_false_guard(struct pair* p, int32 enabled) {
    requires enabled == 0;
    owns guarded_left(p, enabled);
    views p->right;
    requires separate(memory(p->left), memory(p->right));
    ensures result == old(p->right);
} by {
    step() {
        requires enabled != 0 implies separate(guarded_left(p, enabled), memory(p->right)) by close();
    }
}

int32 read_left_with_false_guard(struct pair* p, int32 enabled) {
    requires enabled == 0;
    views p->left;
    ensures result == old(p->left);
} by {
    step() {
        requires enabled != 0 implies separate(guarded_left(p, enabled), memory(p->left)) by close();
    }
}
```

```expect
pass
```
