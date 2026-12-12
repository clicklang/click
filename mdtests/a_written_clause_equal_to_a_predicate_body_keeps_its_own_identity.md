# A written clause equal to a predicate's body keeps its own identity

`requires string::cstr(p)` registers the definitional pair of `cstr(p)` and
its body, `exists (len: uint64) { string::len(p, len) }`. The postcondition
below writes that body itself. A clause's predicate identity is the
unfolding lowered from that clause, so the written postcondition stays an
existential goal, which `witness` opens, even where its lowered term equals
the registered body. Before identities were recorded by clause, a written
clause whose term matched a registered body took on the predicate, and the
goal reached `witness` as `cstr(old(p))`.

```c filename=written_cstr_body.c
int32 written_cstr_body(uint8 p[]) {
    return 0;
}
```

```click
import click::c::string;

verifying "written_cstr_body.c";

int32 written_cstr_body(uint8 p[]) {
    requires string::cstr(p);

    ensures exists (len: uint64) {
        string::len(p, len)
    } by {
        step_until(function.exit);
        reveal(string::cstr(p));
        let found_len = obtain(at(function.entry, exists (found_len: uint64) { string::len(p, found_len) }));
        witness(found_len);
        close();
    }
}
```

```expect
pass
```
