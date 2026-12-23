# A virtual override may not create a member its base method omits

`T::hit` creates a counted member that `S::hit` does not mention. A caller
through `S` would keep the old count and prove 5 where 6 is returned.

```cpp filename=override.cpp function=top profile=normal_only
struct S {
    virtual void hit(int* o) noexcept = 0;
};
struct T : S {
    void hit(int* o) noexcept override { *o = *o + 1; }
};
int use(S& s, int* o) noexcept { s.hit(o); return *o; }
int top(T& t, int* o) noexcept { return use(t, o); }
```

```click
verifying "override.cpp";

authorized resource tok(o: int32*) {}
resource ctl(o: int32*) {
    owns *o;
    owns authority(tok(o));
    fact *o == count(tok(o));
}
extern void S::hit(int* o) {
    owns ctl(o);
    requires *o < 100;
}
void T::hit(int* o) {
    owns ctl(o);
    requires *o < 100;
    produces tok(o);
} by {
    unfold(ctl(o));
    step();
    create(tok(o));
    fold(ctl(o));
    step_until(function.exit);
    close();
}
int use(S& s, int* o) {
    owns ctl(o);
    requires *o == 5;
    ensures result == 5;
}
int top(T& t, int* o) {
    owns ctl(o);
    requires *o == 5;
    ensures result == 5;
}
```

```expect
fail: does not refine the virtual method
```
