Since #7920, a call or a return can't pass unwritten bytes off as written by naming them through another pointer. That held only for constant lengths. This PR closes the same mistake for two variable lengths: the length of the range a call takes, and the length of the unwritten range itself. It also accepts reading and returning a range of variable length that a call filled.

Design check
- Part: call, return and read checks in the kernel (fast)
- Why this part: every read, call and return must know whether its bytes were written
- Fast: clauses are looked up by the unwritten range's address and by its block's base, at most four each. `a_length_only_the_facts_bound_is_checked_by_direct_lookups` (16 to 128 unrelated ranges) and `recording_what_is_held_beside_an_unwritten_range_copies_no_facts` (16 to 1,024 clauses, at a call and at a join). The records sit behind a pointer the resource context already had, so execution frames keep their size
- Slow: none
- Fact-stable: lowering an unwritten clause now also evaluates its start, without facts. The audit on the mdtests with `uninitialized(...)` shows the same single `differs` line as before
- Failure: the existing messages, "read of uninitialized storage" and "has not initialized every byte of it"

## A call of variable length

This verified:

```c
int g(const unsigned char *a, unsigned int n) {
    int r = a[1];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z) {
    return g(z, 4);
}
```

```click
int32 g(const uint8* a, uint32 n) { requires n == 4; views a[0..n]; ensures result == 1; }
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z) {
    requires pp[0] == p;
    requires qq == pp;
    requires z == qq[0];
    owns uninitialized(p[0..4]);
    owns pp[0..1];
    ensures result == 1;
}
```

`z` is `p`, and nobody wrote `p[1]`. With `views a[0..4]` in place of `views a[0..n]`, the call is refused since #7920.

#7920 asks which of the caller's clauses supplies the bytes, but only for a range of constant length. The call now asks two things of a range of any length:

1. Does the clause that covers the whole range hold any of the unwritten bytes?
2. If it may, would a call of the longest range the facts allow pass? With `m <= 6`, `q[k..m]` is checked as a range that ends at 6. Each end is one lookup.

## An unwritten range of variable length

This verified:

```c
void f(unsigned char *p, unsigned char *u, unsigned long n, long z) { }
int top(void) { unsigned char a[4]; f(a, a, 4, 0); return a[3]; }
```

```click
void f(uint8* p, uint8* u, uint64 n, int64 z) {
    requires n == 4;
    requires z == 0;
    requires u == p + z;
    consumes uninitialized(u[0..n]);
    produces p[0..4];
}
int32 top() { ensures result == result; }
```

`f` writes nothing, so `top` returns a byte nobody wrote. With `u[0..4]` in place of `u[0..n]` it is refused since #7920.

An unwritten range whose length is not a constant is recorded as running to the end of its block. The checks from #7902 and #7920 ask which clause owns the unwritten bytes, but they skipped such ranges, because no constant range could be looked up.

What is held later can't tell where such a range ended. After `nop(z + k)` takes and returns one byte of `p[0..n]` as `z[k]`, what is left under `p` starts with `p[0..k]`, which looks like a whole range. So this verified too, with `z` equal to `p` only through two stored pointers:

```c
void nop(unsigned char *q) { }
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long n, unsigned long k) { nop(z + k); int r = z[k]; return r * 0; }
```

The kernel now keeps, for each unwritten range of unknown length, a record of what was held when the range became unwritten: at the function's entry, or as a call returned. A clause is apart from the unwritten range in two cases:

- another clause of the record supplies it;
- it came later, and the unwritten range's own clause is still held whole.

A record shares its facts with the state it was taken from, so taking one copies nothing. Joining two branches merges their records. If more than four clauses share the unwritten range's pointer, the check stops looking and refuses the program instead of guessing.

A returned range of variable length is now also matched to the clause that supplies it under another name. Before, a range with no clause of its own name counted as apart.

Three smaller changes go with it:

- After a call, the caller holds a range as an owner and as a view of it. The lookup for the clause that lends part of it now takes the owner. Without this, `fill(p, n); look(p, h, n)` was refused beside any other unwritten buffer.
- Two unwritten clauses written from one address, such as `p[0..1]` beside `p[m..4]` with `m` unknown, now keep the longer of the two.
- `owns uninitialized(p[i..n])` with 64-bit or unsigned bounds was recorded from `p`, not from `p + i`. It now starts where the clause does. That makes correct programs verify that master refuses, such as reading `z[1]` with `z == p` and `owns p[0..2]` beside `uninitialized(p[2..n])`.

## What a caller keeps beside such a buffer

Two buffers that a function holds at the same time never share a byte. A call that changes one must not cost the caller what it knows about the other. Five kinds of ordinary code needed care:

- `t = 39; fill(u, n); return t;` still returns 39, with `t` a global.
- After `fill(u, n)`, a pointer lent to one call and then another is still known to be written.
- `takeu(y); look(p, 0, n);` gives an unwritten `y[0..4]` away and then lends `p[0..n]`. `free(y)` in place of `takeu(y)` is the same.
- `fill(y, 0, 2); look(p, 0, n);` fills part of `y` first.

- A function that owns `p[0..n]`, consumes `y[0..4]` and only calls `wipe(y, 0, 4)` still hands `p[0..n]` back written.

After `takeu`, `free` or a part fill, no owner of `y` is left, or only pieces of one, so nothing held then tells `p` from `y`. The check now also asks what the function held at its entry: if one clause held all of the lent range and others held every unwritten byte, the two are apart for good. It compares bytes, not names, so memory that is given away in two pieces and comes back as one is not covered, and lending it is refused. The entry's resources are kept as one shared pointer.

## A range a call filled

`fill(u, n)` that consumes `uninitialized(u[0..n])` and produces `u[0..n]` writes every byte of it, but the caller kept the range marked unwritten, so reading or returning it was refused. When a call returns, written, exactly the range that a clause left unwritten, the mark is now emptied. These verify with no extra proof line, and master refuses them:

- filling a buffer of variable length, then reading a byte of it, storing to it or returning it whole;
- filling the rest of a partly written buffer, `fill(buf, len, cap)`, and returning `buf[0..cap]`;
- keeping `buf[0..len]` beside `uninitialized(buf[len..cap])` in a function that declares a local or stores a byte.

A buffer owned as `p` and filled as `z` counts too, once the proof has `z == p`.

The mark stays unless the call's range has the clause's end and starts where the unwritten bytes start or earlier, and unless no other clause could be the source. So a function with two unwritten pieces of one buffer that fills the first and returns it is still refused, as on master. Also still refused, as on master: filling a buffer in two halves, and a fill through a second name whose equality comes only from `a + 1 == b + 1` or from an `if` that compares the pointers.

## Compatibility

**Some correct programs are refused until the proof names an equality or a tighter bound.** The equality is needed when two names are equal only through two stored pointers, or through an index. Four examples. Each verified before without the marked line, and verifies now with it.

1. `z` is `p`, but only through memory.

```c
int g(const unsigned char *q, unsigned long k, unsigned long m) { return 0; }
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long k, unsigned long m) { return g(z, k, m); }
```

```click
int32 g(const uint8* q, uint64 k, uint64 m) { requires k <= m; views q[k..m]; ensures result == 0; }
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 k, uint64 m) {
    owns pp[0..1];
    requires qq == pp;
    requires pp[0] == p;
    requires z == qq[0];
    requires k == 4;
    requires m == 6;
    owns uninitialized(p[0..4]);
    owns p[4..6];
    ensures result == 0;
} by {
    have z == p by close();     // new
    step_until(function.exit);
    close();
}
```

With `k == 3` this is false. It verified before, and is refused now with or without the line.

2. A write through a third name, then a call of variable length.

```c
void g(unsigned char *q, unsigned long s, unsigned long n) { if (s < n) { unsigned char t = q[s]; } }
int f(unsigned char **pp, unsigned char **qq, unsigned char *a, unsigned char *c, unsigned char *d, unsigned long m, unsigned long k) { a[0] = 5; g(c, k, m); return 0; }
```

```click
void g(uint8* q, uint64 s, uint64 n) { requires s <= n; owns q[s..n]; ensures 0 == 0; }
int32 f(uint8** pp, uint8** qq, uint8* a, uint8* c, uint8* d, uint64 m, uint64 k) {
    owns pp[0..1];
    requires qq == pp;
    requires d == pp[0];
    requires qq[0] == c;
    requires a == qq[0];
    requires m <= 6;
    requires k == 2;
    requires k <= m;
    owns uninitialized(d[0..2]);
    owns d[2..6];
    ensures result == 0;
} by {
    have a == d by close();     // new
    step_until(function.exit);
    close();
}
```

3. The length is known only as `m <= 2` and `m != 2`.

```c
void g(unsigned char *q, unsigned int s, unsigned int n) { if (s < n) { unsigned char t = q[s]; } }
int f(unsigned char **pp, unsigned char **qq, unsigned char *a, unsigned char *c, unsigned int m, unsigned int k) { a[0] = 5; g(a, k, m); return 0; }
```

```click
void g(uint8* q, uint32 s, uint32 n) { owns q[0..n]; ensures 0 == 0; }
int32 f(uint8** pp, uint8** qq, uint8* a, uint8* c, uint32 m, uint32 k) {
    owns pp[0..1];
    requires qq == pp;
    requires pp[0] == c;
    requires qq[0] == a;
    requires m <= 2;
    requires m != 2;
    owns uninitialized(c[0..4]);
    ensures result == 0;
} by {
    have m <= 1 by close();     // new
    step_until(function.exit);
    close();
}
```

Without `m != 2` this is false. It verified before, and is refused now.

4. The unwritten range has a variable length.

```c
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned long n) { return z[1]; }
```

```click
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint64 n) {
    views pp[0..1];
    requires qq == pp;
    requires pp[0] == p;
    requires z == qq[0];
    requires 4 <= n and n < 50;
    owns p[0..2];
    owns uninitialized(p[2..n]);
    ensures result == result;
} by {
    have z == p by close();     // new
    step_until(function.exit);
    close();
}
```

Before this change `f` verified without the `have` line, and so did the false version that returns `z[2]`. Now `z[1]` needs the line, and `z[2]` is refused with or without it.

In the author's 3,569 programs, 68 correct ones that master accepts are refused as written, and 288 that master refuses now verify. One `have` line recovers 63 of the 68: an equality for 62, a tighter bound for one. No line recovers the other five:

- a helper writes `a[0..2]` through `z`, then the caller reads `z[1]`. Master refuses this too when the buffer has one name;
- four programs read `z[k + 1]` with an unsigned `k <= 0`, just before the unwritten bytes. `z[k]` with a bounded `k` does recover.

**One gap that master already has now shows through a second name.** A function holds `p[0..m]` written and `uninitialized(p[m..8])`, with `2 <= m`, and returns the fixed piece `p[0..2]`. Master refuses that. It accepted the same function returning `z[0..2]`, with `z` equal to `p` through two stored pointers, because it did not connect the two. Now both are refused, and no line recovers either. The same goes for taking a written piece `p[m..9]` beside `uninitialized(p[0..m])` and handing it straight back.

False programs written to break this change, counted as accepted by the change and by master:

| Set | False programs | Accepted now | Accepted by master |
|---|---|---|---|
| Random calls and function bodies | 3,489 | 0 | 267 |
| Random array indexes | 6,082 | 0 | 66 |
| Hand-written, buffer under two names | about 372 | 0 | not counted |

**Three rarer shapes are refused beside a second unwritten buffer `y`.** Master accepts them. Each verifies when only the contract changes:

- `consumes p[0..m]; consumes z[m..n]; produces p[0..n];` with `z == p`, where `y[0..m]` is consumed. Write `consumes p[m..n]`.
- `views p[0..k]; views p[k..n]; consumes uninitialized(y[0..n]);`, where the body gives `y` away and then lends `p[k..n]`. `consumes` in place of `views` is the same. Write `views p[0..n]`.
- `consumes y[0..n]; consumes uninitialized(p[0..n]);` with `v == y`, where the body calls `fill(v, 0, n)`, fills only part of `p`, and then lends `y[0..n]` or `v[0..n]`. Write `consumes v[0..n]`.

Another author's attack found one more: `consumes uninitialized(x[n..1]); owns p[0..k];` with `x == p + 2` and `k == 2`, and an empty body. Writing `owns p[0..2]` recovers it.

**One hole this change does not close.** In 6,000 random programs with two or three names for a buffer, three false ones are still accepted, as on master. Each returns a range held in two pieces, one of them unwritten, under names that are equal only through two stored pointers. A separate change closes it. The same hole now also reaches a piece that a call filled, which master refuses because it doesn't accept the fill at all:

```c
void fill(unsigned char *q, unsigned long a, unsigned long b);
void f(unsigned char *p, unsigned char *z, unsigned char **o, unsigned char **oo, unsigned long k, unsigned long n) { fill(p, k, n); }
```

```click
extern void fill(uint8* q, uint64 a, uint64 b) { consumes uninitialized(q[a..b]); produces q[a..b]; }
void f(uint8* p, uint8* z, uint8** o, uint8** oo, uint64 k, uint64 n) {
    owns o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    requires k <= n;
    requires n <= 5;
    consumes uninitialized(p[k..n]);
    consumes uninitialized(z[0..k]);
    produces p[0..n];                // false: z[0..k] is unwritten. Verifies; master refuses it
}
```

With `consumes p[k..n]` and no call, master accepts the same false claim.

A further 4,800 random programs fill, wipe, lend and hand back buffers under one or two names, beside globals, parameters or a second buffer. Of 2,124 false ones none is accepted. No correct one that master accepts is lost, and 212 that master refuses verify.

A second author's 3,350 programs about unwritten and filled memory: no correct one lost, 4 gained. One false one is accepted that master refuses, a buffer filled and wiped by calls in a loop and handed back as `uninitialized`. Master accepts such a claim about a constant length without the loop. That gap is known, and is not closed here.

3,000 random programs by a third author, about globals, loans and calls: no correct one lost, 94 gained. On the merge with master, 7 false ones are accepted. All 7 hide the address of a global behind a `let` in a resource, which master doesn't refuse yet.

A further 2,811 programs, 1,497 of them aimed at filling through a second name, show no false program newly accepted. In those, 60 correct ones are lost, all recovered by one equality line, and 215 correct two-name ones are gained.

In the random sets, 178 correct call and body programs are lost and 298 gained; 154 of the lost ones recover with one line, 2 need a line for each byte, and 22 are the gap above. With array indexes, 43 are lost and 340 gained; 25 recover, and 18 do not with anything tried, mostly `z[k / 2]`, `z[k & 1]`, or a bound stated on another variable equal to `k`.

Size: 771 lines added and 78 removed in 11 source files, plus scaling tests and 57 mdtests; 2,924 lines added in 70 files in all.

## Testing

- `scripts/check.sh`, with the C++ and Rust frontends required: 11,125 of 11,125 tests pass, and the 5 fixture suites.
- Merged with master c40bee73b0: mdtests, examples, 7,725 of 7,725 kernel tests, formatting pass. Library tests: 2,921 of 2,924 in the full run, on a loaded machine. The other three hit the 30-second limit, and each passes alone, in 13 to 17 seconds.
- cJSON: 33 of 33 pass, 273,427,825 work units (273,427,525 on the base). Two of its proofs hold an unwritten range at entry; those cost nothing more.
- Fact-stability audit on the whole corpus: the same single `differs` line and 242 refused lines as master.
- Raise-lower audit on the whole corpus: 214 failing, 209 on master. The 5 new ones are in 5 of the new mdtests, one each, of a kind master already has 17 of. Master's binary reports the same 5 on those files, so the fixtures bring them, not the code.
- Work: a function with 21 loads, stores or calls beside 4 to 32 unrelated unwritten locals, unwritten ranges or padded structs costs what it does on master, except beside unwritten ranges of variable length, and for calls of variable length beside unwritten ranges: one more unit for each such range at each load or call (5 where master has 4), at most 2% of the function's work.
- Clippy, all targets: 5 errors, all in master and in files not changed here (`tests/rust_import/generic_layouts.rs`, `src/surface/tests/expansion_tests.rs`).
- 3,569 programs written by the author, compared with master 7cd2653e01: no false one accepted that master refuses, and 178 false ones that master accepts are refused.
- Not run: the full nightly suite. json-c, Bitcoin and the wider C++ and Rust proof files were compared with master only on an earlier version of this branch, with the same results.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2u7KCEWR7Hrig1V4
