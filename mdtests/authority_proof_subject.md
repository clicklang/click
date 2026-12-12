# A proof names population authority as a resource subject

A proof writes a held population authority as its contract does,
`authority(slot(pool, _))`, inside `separate`, `contains` and `*`. Here the
proof states that the authority is separate from the memory the function
owns, and the fact raises back to the same spelling
(`docs/concepts/resources.md`, Populations and authority).

```c filename=authority_proof_subject.c
void touch(int32* pool, int32* p) { p[0] = 1; }
```

```click
authorized resource slot(pool: int32*, p: int32*) {}
verifying "authority_proof_subject.c";
void touch(int32* pool, int32* p) {
    owns authority(slot(pool, _));
    owns p[0..1];
    ensures p[0] == 1;
} by {
    have separate(authority(slot(pool, _)), memory(p[0..1]));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
