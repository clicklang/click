fn main() { let z = std::env::args().count() as u32 - 1; println!("claim: 1 without a panic"); println!("got {}", drop1(1, z)); }
