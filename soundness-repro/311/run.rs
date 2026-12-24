include!("a.rs");
fn main() {
    // Bytes after the struct belong to `after`, which `mu` never touches.
    #[repr(C)]
    struct Around { m: M<u32>, after: [u8; 8] }
    let mut x = Around { m: M { a: 7, b: Box::new(1), c: 0 }, after: [9; 8] };
    mu(&mut x.m);
    let byte = unsafe { *(&raw const x as *const u8).add(16) };
    println!(
        "M<u32>: {} bytes, c at {}; byte 16 is {byte}, claimed 1",
        std::mem::size_of::<M<u32>>(),
        std::mem::offset_of!(M<u32>, c),
    );
    assert_eq!(x.after, [9; 8]);
}
