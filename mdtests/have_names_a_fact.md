# `have name: P` names a fact

A name refers to the checked proposition for the rest of its block.
It can be cited in `deduce(name)` and `have name by close();`. Each arm
can introduce its own local binding.

```click
theorem cite_in_using(x: int32) {
    requires x == 5;
    ensures to_integer(x + 1) == 6 by {
        have five: x == 5;
        deduce(five);
    }
}

theorem named_equalities_support_rewrite(x: int32, y: int32) {
    requires x == 5;
    requires y == x;
    ensures y == 5 by {
        have same: y == x;
        rewrite(y, x);
        have five: x == 5;
        rewrite(x, 5);
        close();
    }
}

theorem cite_in_contradiction(x: int32) {
    requires x == 5;
    requires x != 5;
    ensures false by {
        have five: x == 5;
        close();
    }
}

theorem cite_after_its_proof(x: int32) {
    requires x == 5;
    ensures to_integer(x + x) == 10 by {
        have twice: to_integer(x + x) == 10 by {
            deduce(x == 5);
        }
        deduce(twice);
    }
}

theorem one_name_in_each_arm(x: int32) {
    requires x == 5;
    ensures x == 5 by {
        if x >= 0 {
            have side: x >= 0;
            deduce(x == 5);
        } else {
            have side: x < 0;
            deduce(x == 5);
        }
    }
}
```

```expect
pass
```
