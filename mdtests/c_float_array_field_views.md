# Views of floating-point array fields use element widths

```c filename=float_array_views.c
struct samples {
    long label;
    union {
        float f32[2];
        double f64[2];
    } storage;
};

float all32(struct samples *p) { return p->storage.f32[1]; }
double all64(struct samples *p) { return p->storage.f64[1]; }
float second32(struct samples *p) { return p->storage.f32[1]; }
double second64(struct samples *p) { return p->storage.f64[1]; }
```

```click
verifying "float_array_views.c";

float all32(struct samples *p) {
    views p->storage.f32;
    requires isfinite(p->storage.f32[1]);
    ensures result == p->storage.f32[1];
}

double all64(struct samples *p) {
    views p->storage.f64;
    requires isfinite(p->storage.f64[1]);
    ensures result == p->storage.f64[1];
}

float second32(struct samples *p) {
    views p->storage.f32[1..2];
    requires isfinite(p->storage.f32[1]);
    ensures result == p->storage.f32[1];
}

double second64(struct samples *p) {
    views p->storage.f64[1..2];
    requires isfinite(p->storage.f64[1]);
    ensures result == p->storage.f64[1];
}
```

```expect
pass
```
