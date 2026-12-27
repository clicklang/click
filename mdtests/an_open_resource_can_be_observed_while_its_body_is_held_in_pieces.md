# An open resource can be observed while its body is held in pieces

`rd` gives `s[0]` back beside `s[1]`. Together they are still the whole body.

```c filename=an_open_resource_can_be_observed_while_its_body_is_held_in_pieces.c
int rd(int *p) { return *p; }
int f(int *s) { int a; a = rd(s); a = *s; a = *s; return a; }
```

```click
verifying "an_open_resource_can_be_observed_while_its_body_is_held_in_pieces.c";
resource each(p: int32*) {
    forall (k: int32) where 0 <= k and k < 2 { owns p[k..k + 1]; }
    fact *p == 1;
}
int32 rd(int32* p) { views *p; ensures result == *p; }
int32 f(int32* s) { owns each(s); ensures result == 1; } by {
    step();
    with (each(s)) { observe(each(s)); step(); observe(each(s)); step(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
