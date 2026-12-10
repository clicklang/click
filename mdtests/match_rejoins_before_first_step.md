# A function-entry match rejoins before the first statement
```c filename=probe.c
int32 probe(void) { return 7; }
```
```click
verifying "probe.c";

spec enum Model { Here, Missing }
resource cell() { field model: Model; }

int32 probe() {
    owns r: cell();
    ensures result == 7;
} by {
    match r.model {
        Model::Here => {  },
        Model::Missing => {},
    }
    step();
    close();
}
```

```expect
pass
```
