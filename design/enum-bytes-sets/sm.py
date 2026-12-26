import re,sys
for b in open(sys.argv[1]).read().split('\n@'):
    print(b.split('\n')[0].lstrip('@'),' '.join('!' if 'UNSOUND' in l else l.split()[0]+('+' if ' OK ' in l else '-') if 'CAPTURE' not in l and 'RUSTC' not in l else l[:180] for l in b.split('\n')[1:] if l.strip()))
