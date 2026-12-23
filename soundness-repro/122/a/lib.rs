pub fn t(x: i32) -> i32 { let y = 2; let mut p = &x; assert_eq!(*p, { p = &y; 2 }); *p }
