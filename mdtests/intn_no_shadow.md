# A user width operation has only its declared meaning

```click
bound Format<T> { function bits() -> Integer; }
function size() -> Integer { 3 }
instance Format<int32> { function bits = size; }
theorem custom() {
    ensures Format::bits<int32>() == 3 by { reveal(Format::bits<int32>()); close(); }
    ensures Format::bits<int32>() != intn::bits<int32>() by {
        reveal(Format::bits<int32>());
        have intn::bits<int32>() == 32;
        close();
    }
}
```

```expect
pass
```
