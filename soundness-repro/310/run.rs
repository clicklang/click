include!("a.rs");
fn word1<T>(p: &T) -> u64 {
    unsafe { *(p as *const T as *const u64).add(1) }
}
fn main() {
    let mut p = P::<[u32]> { v: vec![1, 2, 3].into_boxed_slice(), n: 0 };
    pg(&mut p);
    println!("P<[u32]>: word 1 is {}, claimed 1", word1(&p));
    let mut o = O::<[u32]> { v: Some(vec![1, 2, 3].into_boxed_slice()), n: 0 };
    og(&mut o);
    println!("O<[u32]>: word 1 is {}, claimed 1", word1(&o));
}
