use std::mem::MaybeUninit;
pub enum E { A(u32), B }
pub enum G { A(u32), B(u8) }
pub enum U { A, B }
#[derive(Clone,Copy)] pub struct P { pub a: u32, pub b: u8 }
fn t<T>(name:&str, f: fn(&mut T)) { unsafe { let n=std::mem::size_of::<T>(); let mut r=vec![vec![];2]; for (i,fill) in [17u8,34].iter().enumerate() { let mut m = MaybeUninit::<T>::uninit(); std::ptr::write_bytes(m.as_mut_ptr() as *mut u8, *fill, n); f(&mut *m.as_mut_ptr()); for o in 0..n { r[i].push(std::ptr::read_volatile((m.as_ptr() as *const u8).add(o))); } } let un:Vec<usize>=(0..n).filter(|&o| r[0][o]!=r[1][o]).collect(); println!("{name:24} size {n:2} not written: {un:?}"); } }
macro_rules! c { ($n:expr,$t:ty,$v:expr) => {{ #[inline(never)] fn g(p:&mut $t){ unsafe{std::ptr::write(p,std::hint::black_box($v))} } t::<$t>($n,g); #[inline(never)] fn k(p:&mut $t){ *p=$v; } t::<$t>(concat!($n," const"),k); }} }
fn main(){ c!("Option<u32> None",Option<u32>,None); c!("Option<u32> Some",Option<u32>,Some(9)); c!("Option<u8> None",Option<u8>,None); c!("Option<u64> Some",Option<u64>,Some(9)); c!("Option<u64> None",Option<u64>,None);
c!("Result<u32,u8> Ok",Result<u32,u8>,Ok(9)); c!("Result<u32,u8> Err",Result<u32,u8>,Err(9)); c!("Result<u32,u32> Err",Result<u32,u32>,Err(9)); c!("Result<u64,u32> Err",Result<u64,u32>,Err(9)); c!("Option<P> Some",Option<P>,Some(P{a:1,b:2})); c!("Option<P> None",Option<P>,None);
c!("E::A",E,E::A(9)); c!("E::B",E,E::B); c!("G::A",G,G::A(9)); c!("G::B",G,G::B(9)); c!("U::A",U,U::A); c!("Option<bool> None",Option<bool>,None); c!("Option<char> None",Option<char>,None); c!("Option<&u8> None",Option<&u8>,None); }
