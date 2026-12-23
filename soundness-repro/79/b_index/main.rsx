fn main() { let z = std::env::args().count(); println!("claim: 1 without a panic"); println!("got {}", ix(&[1], z + 4)); }
