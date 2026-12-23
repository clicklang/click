exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_ts4.py').read().split("t('plain'")[0].replace("7654q","7654r"))
E='p[0] == old(p[0])'
t('let2',AB,'requires a[0] == b[0]; ensures let c = a; let d = b; d[0] == c[0]','old(p), p',ens=E)
t('letidx',AB,'requires a[0] == b[0]; ensures let i = 0; b[i] == a[i]','old(p), p',ens=E)
t('letval',AB,'requires a[0] == b[0]; ensures let v = a[0]; let w = b[0]; w == v','old(p), p',ens=E)
t('recf',AB,'requires sm(a, 2) == sm(b, 2); ensures sm(b, 2) == sm(a, 2)','old(p), p',pre='function sm(a: int32*, n: int32) -> int32 { if n <= 0 { 0 } else { a[n - 1] } }\n',body='p[3] = 2;',ens='sm(p, 2) == sm(old(p), 2)')
