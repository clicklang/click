# A call reads part of a resource held since entry

`owns buf4(p)` publishes a view of its bytes at entry. That view does not keep
`step()` from opening the resource whose bytes the call borrows.

```c filename=a_call_reads_part_of_a_resource_held_since_entry.c
int rd(const unsigned char *p);
void f(unsigned char *p) { rd(p); }
```

```click
verifying "a_call_reads_part_of_a_resource_held_since_entry.c";
resource buf4(p: uint8*) { owns p[0..4]; }
extern int32 rd(const uint8* p) { views p[0..1]; ensures result == (p[0] as int32); }
void f(uint8* p) { owns buf4(p); ensures p[0] == old(p[0]); } by {
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
