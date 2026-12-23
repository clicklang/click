pub fn t(x: i32) -> i32 { let y = 2; let mut p = &x; let a = *p; p = &y; assert_eq!(a, 2); *p }
