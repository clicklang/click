fn main() { let z = std::env::args().count() - 1; println!("claim: 5 without a panic"); println!("got {}", div(Some(5), 1, z)); }
