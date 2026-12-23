fn main() { let n = std::env::args().count() + 8; println!("claim: 5 without a panic"); println!("got {}", pick(Some(5), n)); }
