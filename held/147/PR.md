# Require authority to read a global in a threaded program

**False claim.** A function could read a mutable global that its contract neither owned nor viewed, even while another thread was writing it. In this pthread program Click proved that `run` returns 0; compiled, it returned 7:

```c
static int g;
void *w(void *p) { int *n = p; *n = 7; return NULL; }
int get(void) { int a; a = g; return g - a; }
int run(int *p) {              /* called as run(&g) */
    pthread_t t;
    int r;
    if (pthread_create(&t, NULL, w, p) != 0) { return 0; }
    r = get();
    pthread_join(t, NULL);
    return r;
}
```

`get` had only `ensures result == 0`, so nothing told its caller that it reads `g`.

**Cause.** A read through a pointer had to find `owns` or `views` for the bytes. A read of a global or `static` object by name did not.

**Fix.** With `runtime "modeled-pthread"`, static storage that is not constant is marked shared when it is declared, and a program read of a shared block needs `owns` or `views`, as a read through a pointer does. The check is one block lookup. `RESOURCE_SEMANTICS_VERSION` goes from 80 to 81.

**Who is affected.** Only programs that select the pthread runtime. Their functions must now state the globals they read, which is a new documented rule (one paragraph in `docs/reference/language/c.md`). Constant objects need no clause. No checked-in example or mdtest needed an edit. C++ and Rust are unaffected: selecting the pthread runtime for either is already refused.

**Tests**
- Three new mdtests: a scalar and a struct global read without authority are refused; owned, viewed and constant reads verify.
- `scripts/check.sh` passed on 2d3f9735 (10,840 tests, plus the separate stages), including the C++ suite; the Rust (Charon) suite was skipped. `cargo test --no-run` without the gate feature builds.
- From the CLI, 12 unauthorised reads that db0936f8 accepts are refused: array elements, struct fields and copies, `static` locals, reads through `&g`, conditions, call arguments and a view of the wrong range. The true versions with `owns` or `views` that I ran verify, and the same reads without the pthread runtime are unchanged.
- Not run: the nightly suite, Clippy, and the Rust (Charon) suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LUVYXGR4ZaPaqJwbP
