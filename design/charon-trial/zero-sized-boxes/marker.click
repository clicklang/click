verifying "marker.rs";

// A box of a zero-sized type, `Box<Marker>`, owns a zero-byte allocation:
// `Box::new` returns a non-null, aligned pointer whose allocation and `*b`
// are empty ranges, and its drop frees no block.

fn zero_sized_boxes::make() -> Box<zero_sized_boxes::Marker> {
    produces Box<zero_sized_boxes::Marker>(result);
    ensures result != 0;
}

fn zero_sized_boxes::discard(b: Box<zero_sized_boxes::Marker>) {
    consumes Box<zero_sized_boxes::Marker>(b);
}

fn zero_sized_boxes::round() {
    ensures true;
}
