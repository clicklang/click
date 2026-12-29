# A member a call returns holds written memory

`checkout` consumes `*p` and returns it inside a member whose body claims it
written. The caller's own store no longer counts after the call, so the member
is what says that `first` may be read.

```c filename=t.c
struct payload { int value; };
void checkout(int *pool, struct payload *p) {}
int f(void)
{
	int pool = 0;
	struct payload first;
	first.value = 1;
	checkout(&pool, &first);
	int r = first.value;
	return r;
}
```

```click
authorized resource item(pool: int32*, p: struct payload*) {
    owns *p;
}
verifying "t.c";
void checkout(int32* pool, struct payload* p) {
    owns authority(item(pool, _));
    consumes *p;
    requires defined(count(item(pool, _)) + 1);
    requires count(item(pool, p)) == 0;
    produces item(pool, p);
    ensures count(item(pool, _)) == old(count(item(pool, _))) + 1;
    ensures count(item(pool, p)) == 1;
} by {
    create(item(pool, p));
}
int32 f() {
    ensures result == result;
} by {
    step();
    step();
    step();
    step();
    create(authority(item(&pool, _)));
    step();
    with(item(&pool, &first)) {
        step();
        step();
    }
    destroy(item(&pool, &first));
    destroy(authority(item(&pool, _)));
}
```

```expect
pass
```
