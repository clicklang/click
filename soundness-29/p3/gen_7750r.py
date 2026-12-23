import re

B='/tmp/claude-0/s/559362094638/scratchpad/p3/7750r/'
exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_7737r.py').read().split('def t(')[0].replace('7737r/','7750r/'))
D='use core::ptr;\n'
def g(n,src,cl,k='F'): z(k,n,src,cl)
# generic fn contracts mentioning a step
g('step','pub fn g<T>(p: &[T; 2]) -> usize { 8 }\npub fn f(p: &[i32; 2]) -> usize { g(p) }\n','fn u::g<T>(p: &[T; 2]) -> usize { ensures result == 8; }\nfn u::f(p: &[i32; 2]) -> usize { ensures result == 8; }\n','T')
g('adr','pub fn g<T>(p: &T, q: &T) -> i32 { 1 }\npub fn f(p: &i32, q: &i32) -> i32 { g(p, q) }\n','fn u::g<T>(p: &T, q: &T) -> i32 { ensures address(p + 1) == address(p) + 8u64; }\nfn u::f(p: &i32, q: &i32) -> i32 { ensures address(p + 1) == address(p) + 8u64; }\n')
g('adr1','pub fn g<T>(p: &T) -> i32 { 1 }\npub fn f(p: &i32) -> i32 { g(p) }\n','fn u::g<T>(p: &T) -> i32 { ensures result == 1; ensures address(p + 1) == address(p) + 8u64; }\nfn u::f(p: &i32) -> i32 { ensures address(p + 1) == address(p) + 8u64; }\n')
g('hi','pub fn g<T>(p: &T) -> i32 { 1 }\npub fn f(p: &i32) -> i32 { g(p) }\n','fn u::g<T>(p: &T) -> i32 { ensures address(p) <= 18446744073709551608u64; ensures result == 1; }\nfn u::f(p: &i32) -> i32 { ensures address(p) <= 18446744073709551608u64; ensures result == 1; }\n')
g('sep','pub fn g<T>(p: &mut T, q: &mut T) -> i32 { 1 }\npub fn f(p: &mut i32, q: &mut i32) -> i32 { g(p, q) }\n','fn u::g<T>(p: &mut T, q: &mut T) -> i32 { ensures result == 1; ensures p != q; }\nfn u::f(p: &mut i32, q: &mut i32) -> i32 { ensures result == 1; ensures p != q; }\n','T')
g('zsep','pub struct Z;\npub fn g<T>(p: &mut T, q: &mut T) -> i32 { 1 }\npub fn f(p: &mut Z, q: &mut Z) -> i32 { g(p, q) }\n','fn u::g<T>(p: &mut T, q: &mut T) -> i32 { ensures result == 1; ensures p != q; }\nfn u::f(p: &mut Z, q: &mut Z) -> i32 { ensures result == 1; ensures p != q; }\n')
g('zeq','pub struct Z;\npub fn g<T>(p: &mut T, q: &mut T) -> bool { core::ptr::eq(p, q) }\npub fn f(p: &mut Z, q: &mut Z) -> bool { g(p, q) }\n','fn u::g<T>(p: &mut T, q: &mut T) -> bool { ensures result == false; }\nfn u::f(p: &mut Z, q: &mut Z) -> bool { ensures result == false; }\n')
g('sl','pub fn g<T>(p: &[T]) -> usize { p.len() }\npub fn f(p: &[i32]) -> usize { g(p) }\n','fn u::g<T>(p: &[T]) -> usize { ensures result == p.len(); ensures result <= 1152921504606846975; }\nfn u::f(p: &[i32]) -> usize { ensures result <= 1152921504606846975; }\n')
g('sl8','pub fn g<T>(p: &[T]) -> usize { p.len() }\npub fn f(p: &[u8]) -> usize { g(p) }\n','fn u::g<T>(p: &[T]) -> usize { ensures result <= 1152921504606846975; }\nfn u::f(p: &[u8]) -> usize { ensures result <= 1152921504606846975; }\n')
g('slok','pub fn g<T>(p: &[T]) -> usize { p.len() }\npub fn f(p: &[i32]) -> usize { g(p) }\n','fn u::g<T>(p: &[T]) -> usize { ensures result == p.len(); }\nfn u::f(p: &[i32]) -> usize { ensures result == p.len(); }\n','T')
g('swap','pub fn g<T: Copy>(p: &mut T, q: &mut T) { let t = *p; *p = *q; *q = t; }\npub fn f(p: &mut i32, q: &mut i32) { g(p, q) }\n','fn u::g<T>(p: &mut T, q: &mut T) { ensures *p == old(*q); ensures *q == old(*p); }\nfn u::f(p: &mut i32, q: &mut i32) { ensures *p == old(*q); }\n','T')
g('idx','pub fn g<T: Copy>(p: &[T], i: usize) -> T { p[i] }\npub fn f(p: &[u8], i: usize) -> u8 { g(p, i) }\n','fn u::g<T>(p: &[T], i: usize) -> T { requires i < p.len(); ensures result == p[i]; }\nfn u::f(p: &[u8], i: usize) -> u8 { requires i < p.len(); ensures result == p[i]; }\n','T')
g('al','pub fn g<T>(p: &T) -> i32 { 1 }\npub fn f(p: &u8) -> i32 { g(p) }\n','fn u::g<T>(p: &T) -> i32 { ensures result == 1; ensures aligned(p, 8); }\nfn u::f(p: &u8) -> i32 { ensures result == 1; ensures aligned(p, 8); }\n')
g('szo','pub fn g<T>(p: &T) -> usize { core::mem::size_of::<T>() }\npub fn f(p: &u8) -> usize { g(p) }\n','fn u::g<T>(p: &T) -> usize { ensures result == 8; }\nfn u::f(p: &u8) -> usize { ensures result == 8; }\n')
