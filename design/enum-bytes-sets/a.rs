use std::mem::MaybeUninit;
#[inline(never)] pub fn none(p: &mut Option<u32>) { *p = None; }
#[inline(never)] pub fn err(p: &mut Result<u32,u8>) { *p = Err(1); }
#[inline(never)] pub fn o64(p: &mut Option<u64>) { *p = Some(1); }
pub enum E { A(u32), B }
#[inline(never)] pub fn eb(p: &mut E) { *p = E::B; }
unsafe fn t<T>(name:&str, off: usize, f: fn(&mut T)) { let mut out=vec![]; for fill in [17u8,34] { let mut m = MaybeUninit::<T>::uninit(); std::ptr::write_bytes(m.as_mut_ptr() as *mut u8, fill, std::mem::size_of::<T>()); f(&mut *m.as_mut_ptr()); out.push(std::ptr::read_volatile((m.as_ptr() as *const u8).add(off))); } println!("{name} size {} byte {off}: {:?}", std::mem::size_of::<T>(), out); }
fn main(){ unsafe { t("Option<u32>=None",5,none); t("Result<u32,u8>=Err(1)",6,err); t("Option<u64>=Some(1)",5,o64); t("E::B",5,eb); } }
