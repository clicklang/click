from go import go
B='(p as (uint8 *))'; W='sizeof(Option<T>)'
for ex in [f'requires {W} == 16;',f'requires {W} >= 16;']:
  for c in [f'owns uninitialized({B}[8..{W}]);', f'owns uninitialized({B}[8..16]);', f'consumes {B}[8..16]; produces uninitialized({B}[8..16]);', f'consumes {B}[0..{W}]; produces {B}[0..8]; produces uninitialized({B}[8..{W}]);', f'consumes *p; produces {B}[0..8]; produces uninitialized({B}[8..16]);',f'owns {B}[0..8]; owns uninitialized({B}[8..{W}]);', f'owns uninitialized({B}[0..{W}]);']:
    for end in ['get(&a)','let b = a; 7']:
      go('Option<T>','','',end,take=ex+' '+c,extra=ex,end=end)
