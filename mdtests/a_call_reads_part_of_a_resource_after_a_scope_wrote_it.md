# A call reads part of a resource after a scope wrote it

Closing the scope publishes a view of the bytes `buf4(p)` holds. The call borrows
the bytes themselves, so `step()` opens the resource for it.

```c filename=a_call_reads_part_of_a_resource_after_a_scope_wrote_it.c
int rd(const unsigned char *p);
int f(unsigned char *p) { *p = 1; return rd(p); }
```

```click
verifying "a_call_reads_part_of_a_resource_after_a_scope_wrote_it.c";
resource buf4(p: uint8*) { owns p[0..4]; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
int32 f(uint8* p) { owns buf4(p); ensures result == 1; } by {
    with (buf4(p)) { step(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
