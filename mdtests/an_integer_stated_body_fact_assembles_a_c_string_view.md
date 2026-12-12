# An Integer-stated body fact for a C string view

A C string view `cstr_at(p, len)` is assembled from a local buffer's bytes
when the proof holds each of its body facts, among them
`forall (k: uint64) { 0u64 <= k and k < len + 1u64 implies defined(p[k]) }`,
read with C's `uint64` addition. A sidecar's arithmetic is Integer, so the
same fact written there reads `to_integer(k) < to_integer(len) + 1`. Below,
`len` is `n as uint64`, a value the proof knows only through `n == 2`. The
Integer fact states the C one once `len + 1u64` stays in range, which
`n as uint64 + 1 <= 18446744073709551615` gives. The variadic `snprintf`
interface also needs to match the iterated view through `string_arg` to the
local array's bytes; that transition currently fails
([`a_local_snprintf_string_needs_a_matching_view.md`](a_local_snprintf_string_needs_a_matching_view.md)).

```c filename=integer_stated_cstr.c
int snprintf(char *buf, unsigned long size, const char *fmt, ...);

int copy_name(char *buf, int n)
{
	char tmp[3];
	tmp[0] = 'a';
	tmp[1] = 'b';
	tmp[2] = '\0';
	return snprintf(buf, 8, "%s", tmp);
}
```

```click
import click::c::stdio;
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "integer_stated_cstr.c";

int32 copy_name(char buf[], int32 n) {
    requires n == 2;
    owns buf[0..8];
    ensures result == n;
} by {
    step();
    step();
    step();
    step();
    have n as uint64 + 1 <= 18446744073709551615;
    have tmp[n as uint64] == 0u8 by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 2u64 implies tmp[k] != 0u8 } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(tmp[k]) } by { enumerate(); }
    have forall (k: uint64) { 0u64 <= k and k < n as uint64 implies tmp[k] != 0u8 } by {
        intro() {
            intro() {
                have k < 2u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 2u64 implies tmp[k] != 0u8 }, k);
                close();
            }
        }
    }
    have forall (k: uint64) { 0u64 <= k and k < n as uint64 + 1u64 implies defined(tmp[k]) } by {
        intro() {
            intro() {
                have k < 3u64 by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < 3u64 implies defined(tmp[k]) }, k);
                close();
            }
        }
    }
    step(snprintf, { n0: n as uint64 });
}
```

```expect
pass
```
