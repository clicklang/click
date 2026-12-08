# Resource unfold rejects a using list

Resource unfolding uses facts from the current proof context. The tactic
accepts a resource target and its guards are ordinary proof obligations.

```c filename=unfold_rejects_using_list.c
void noop(void) {}
```

```click
verifying "unfold_rejects_using_list.c";

resource token() {}

void noop() {
    owns token();
} by {
    unfold(token()) using { true; };
    close();
}
```

```expect
fail: `unfold` takes no `using` list; its guards are ordinary proof obligations
```
