# Signed induction can prove its domain from an order chain

The implicit closer proves `n >= 0` from the two requirements before
`induct(n)` introduces the hypothesis. The proof needs no explicit bound on
`n` in the theorem statement.

```click
theorem domain_from_a_chain(n: int32, m: int32) {
    requires 0 <= m;
    requires m <= n;
    ensures n == n by {
        let ih = induct(n);
        close();
    }
}
```

```expect
pass
```
