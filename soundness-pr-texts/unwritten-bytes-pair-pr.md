Title: Refuse unwritten bytes under every name and at every length

Click could prove a function correct although it read, passed on or returned bytes that nobody wrote. #7902 and #7920 stopped that for ranges of constant length whose names a stated equality links. This PR closes two gaps they left: names that are equal through a load, an index or a shared offset, and ranges of variable length. It also accepts reading and returning a range that a call filled.

The two parts can't land apart. Part 2 alone accepts two kinds of false programs that master refuses, and part 1 is what refuses them.

Design check, part 1 (names)
- Part: read, call and return checks in the kernel (fast)
- Why this part: every one of them must know whether its bytes were written
- Fast: one read of the address class of the pointer and of its indexed element, one exact cell lookup per name. Each padded object is filed once for a proof. `stated_pointers_are_found_by_class_without_a_scan`; `a_statement_does_not_file_the_padded_objects_again` (2, 5 and 10 structs)
- Slow: none
- Fact-stable: no term changes and no fact is added
- Failure: the existing messages, "read of uninitialized storage" and "has not initialized every byte of it"

Design check, part 2 (lengths)
- Part: the same checks (fast)
- Why this part: the same
- Fast: clauses are looked up by the unwritten range's address and by its block's base, at most four each. `a_length_only_the_facts_bound_is_checked_by_direct_lookups` (16 to 128 unrelated ranges); `recording_what_is_held_beside_an_unwritten_range_copies_no_facts` (16 to 1,024 clauses)
- Slow: none
- Fact-stable: lowering an unwritten clause now also evaluates its start, without facts
- Failure: the same messages

## Part 1: every name of the bytes

This verified, and `g` returns a byte nobody wrote:

```c
void f(unsigned char *p, unsigned char *z, unsigned char **o, unsigned char **oo,
       unsigned long m, unsigned long n) { }
int g(void) {
    unsigned char a[2]; unsigned char *c[1];
    a[1] = 1; c[0] = a;
    f(a, a, c, c, 1, 2);
    return a[0];
}
```
```click
void f(uint8* p, uint8* z, uint8** o, uint8** oo, uint64 m, uint64 n) {
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    requires m <= n;
    owns o[0..1];
    consumes p[m..n];
    consumes uninitialized(z[0..m]);
    produces p[0..n];
}
int32 g() { ensures 0 <= result; }
```

The same happened with a struct's padding, read through an equal pointer or, under a single name, through `o[k]` with `requires k < 2; owns o[k][0..1];`.

Unwritten bytes are recorded under one name of a pointer, and the lookup followed stated equalities only. Now each address class of the equality graph keeps the pointers it can be named by, and the lookup reads that class. The padding of a clause such as `owns o[k][0..1]`, which was skipped at entry, is now marked from the range the clause lowers to. A store at a variable index counts as writing its bytes when they are read under an equal name at the same index.

## Part 2: every length

This verified. `z` is `p`, and nobody wrote `p[1]`:

```c
int g(const unsigned char *a, unsigned int n) {
    int r = a[1]; int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z) { return g(z, 4); }
```
```click
int32 g(const uint8* a, uint32 n) { requires n == 4; views a[0..n]; ensures result == 1; }
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z) {
    requires pp[0] == p; requires qq == pp; requires z == qq[0];
    owns uninitialized(p[0..4]); owns pp[0..1];
    ensures result == 1;
}
```

So did a function that consumes `uninitialized(u[0..n])` with `n == 4`, writes nothing and produces `p[0..4]`.

- **A call of variable length** was not checked against the unwritten bytes at all. It is now checked at the longest length the facts allow.
- **An unwritten range of variable length** was skipped when asking which clause owns the bytes. The kernel now keeps a record of what was held when the range became unwritten, and asks that. Taking a record copies no facts.
- **Two buffers held at once** never share a byte, so a change to one keeps what is known about the other, also after one of them is given away.
- **A range a call filled** is no longer left marked unwritten. Filling a buffer of variable length and then reading or returning it verifies with no extra line, and master refuses it.

## One existing test changes

`reading_storage_named_by_a_neighbour_visits_only_its_own_line` required a read to cost the same beside no unrelated equality as beside 1,024. A read now also asks for its pointer's class, and the class's two cached roots are looked up again once any other classes join. The test now requires equal work for 1, 2, 4, 16, 128 and 1,024 equalities, and at most 2 units (228 to 230) from none to one.

## Correct programs newly refused

One line usually repairs them. The common case is a second name that equals the first only through two stored pointers or an index:

```click
} by {
    have z == p by close();     // new
    step_until(function.exit);
    close();
}
```

| Shape | Way round |
|---|---|
| Passing, reading or writing beside unwritten bytes through such a name | `have z == p by close();` |
| A length known only as `m <= 2` and `m != 2` | `have m <= 1 by close();` |
| The written part is `p[0..m]` with `requires m == 2`, read through such a name | write `p[0..2]` and `p[2..4]` |
| `consumes p[0..m]; consumes z[m..n]; produces p[0..n];` beside a second unwritten buffer | `consumes p[m..n]` |
| `views p[0..k]; views p[k..n];` lent again after a second buffer is given away | `views p[0..n]` |
| `consumes y[0..n]` lent again as `v` after filling part of another buffer | `consumes v[0..n]` |
| `consumes uninitialized(x[n..1]); owns p[0..k];`, `x == p + 2`, `k == 2` | `owns p[0..2]` |
| `consumes p[0..1]; owns p[1..n];` beside `owns uninitialized(z[3..n]); owns z[0..3];`, two buffers | `consumes p[0..n]; produces p[1..n];` |
| `consumes z[m..k]; consumes p[k..n]; consumes p[0..m]; produces p[0..n];` with `z == p`, beside a second unwritten buffer | name every piece by `p` |
| `c2 = same(c + 4)`, a store at `c2[i]` with `i == -4` just before unwritten bytes | `c2[-4]` or `c[0]` |
| `memset(p, 0, 8)`, then a padding byte through an equal pointer | the `instantiate` that reading it through `p` needs |
| `q + n == a + n`; store `q[i]`, read `q[j]` with `i == j` | read `q[i]` or `a[j]` |
| `q + n == a + n`; `memcpy(q + i, b, 1)`, then `q[i]` | `q[i] = b[0]` |

With no way round found:
- `w = o[k] + i; w[1] = 7; return w[1];`, a padding byte at a variable element. Master refuses it with `p + i`.
- Reading, writing or copying padding through a name linked only by stored pointers. Master refuses it with `requires z == p`.
- Returning a fixed piece `z[0..2]` of a written `p[0..m]`, `2 <= m`, beside `uninitialized(p[m..8])`. Master refuses it as `p[0..2]`.
- Lending `owns p[k..n]` again beside `uninitialized(z[0..k])`, or calling `fill(p, k, n)` where the unwritten range is `z[k..n]`, when only stored pointers link `z` to `p` and `n` is not a constant. Master refuses both with `z == p` stated.
- `z[k + 1]` with an unsigned `k <= 0` just before the unwritten bytes, `z[k / 2]`, `z[k & 1]`, or an index bounded through another variable.

In the generated sets the pair refuses 42 correct programs that master verifies, 12 of them among 2,598 whose buffers are handed back and 1 among 1,566 with new shapes. It verifies 95 in those two sets that master refuses. In another 988 programs it refuses 7 more than master, all of the shapes above.

## Still open

- `owns uninitialized(o[k][0..1])` stops with an internal error. It is refused, so not unsound.
- `owns uninitialized(a)` promises that a function takes no initialization away. A function that calls an extern which hands `a` back unwritten keeps that promise unchecked, so its caller can read an unwritten byte. This needs an assumed contract and is open on master too. One such program is accepted here and refused by master, because it refills a variable-length buffer in a loop; without the loop master accepts it as well. A separate fix follows.

## Checked

Size against master: +1,092/−162 lines of source, the rest tests (74 new mdtests).

On 29cdcb2a5, which includes master 395ee5a2f and so #8001's joins at a symbolic offset:
- the full gate, Rust imports included: 11,194 unit tests and 5 of 5 fixture suites
- Clippy
- `audit.sh raise-lower`: the same 17 failures as master. `audit.sh fact-stability`: none
- 988 generated programs: no false one accepted
- 1,554 more false programs, 772 of them joining, splitting or returning ranges that meet at a symbolic end: none accepted, where master accepts 5. Of 1,798 correct ones 810 verify, against 754 on master, and 2 that master verifies are refused
- 100 programs that join or split ranges at a symbolic offset: none of 60 false ones accepted, and 20 correct ones verify that did not before

On cf74babc7, the same code before that merge:
- cJSON: 33 of 33 functions verify on master and here, 0.29% more work in total

On 767dd1743, the same code but for the lookup #8002 repaired:
- 7,114 false programs from one generator, 1,434 of them aimed at the function where the two parts meet, and about 4,900 from another: none accepted

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
