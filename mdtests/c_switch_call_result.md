# A proof can step into a switch case and name a call result

```c filename=switch_call_result.c
long answer(void) {
    return 7;
}

int selected(int tag) {
    switch (tag) {
    case 6:
        return answer();
    default:
        return 0;
    }
}

int after_default(int tag) {
    switch (tag) {
    case 6:
        return 0;
    default:;
    case 7:
        return answer();
    }
}

int conditional_break(int stop) {
    int value = 0;
    switch (6) {
    case 6:
        if (stop) break;
        value = 9;
        break;
    default:
        return 7;
    }
    return value;
}
```

```click
verifying "switch_call_result.c";

int64 answer() {
    ensures result == 7;
}

int32 selected(int32 tag) {
    requires tag == 6;
    ensures result == 7 by {
        step();
        step();
        have call(answer, 0).result == 7 by close();
        step();
        close();
    }
}

int32 after_default(int32 tag) {
    requires tag == 0;
    ensures result == 7 by {
        step_until(call(answer, 0).entry);
        step();
        have call(answer, 0).result == 7 by close();
        step();
        close();
    }
}

int32 conditional_break(int32 stop) {
    ensures stop != 0 implies result == 0;
    ensures stop == 0 implies result == 9;
}
```

```expect
pass
```
