# Folding a field endpoint outside its bounds is refused

A resource field that selects a memory-range endpoint is an ordinary proposed
field when the resource is folded, and the range it selects must be one the
folder owns. Here the proposal `capacity + 1` puts the start past the end. The
range `data[capacity + 1..capacity]` names no cell, but whoever unfolds the
resource is given `start <= end` from it, so taking it out of
`data[0..capacity]` needs that order proved. It is false, so the fold is
refused before the body fact `start <= capacity` is reached. The positive
counterpart is [`resource_field_memory_endpoint.md`](resource_field_memory_endpoint.md).

```c filename=resource_field_memory_endpoint_rejects_out_of_bounds_fold.c
void make(int32* data, int32 capacity) {}
```

```click
resource zero_suffix(data: int32*, capacity: int32) {
    field start: int32;
    owns data[start..capacity];
    fact 0 <= start;
    fact start <= capacity;
}

verifying "resource_field_memory_endpoint_rejects_out_of_bounds_fold.c";

void make(int32* data, int32 capacity) {
    requires 0 <= capacity;
    requires capacity < 1000;
    consumes data[0..capacity];
    produces suffix: zero_suffix(data, capacity);
} by {
    let suffix = fold(zero_suffix(data, capacity), { start: capacity + 1 });
}
```

```expect
fail: fold requires ownership of the complete instance body
```
