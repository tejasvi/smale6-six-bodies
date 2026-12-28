# The statement of the theorem

| file | contents |
|---|---|
| [`C133N6/StatementV1.lean`](C133N6/StatementV1.lean) | the definitions and the sentence `C133N6.MainTheorem6` that the full proof proves |
| [`STATEMENT6.lean`](STATEMENT6.lean) | the same sentence with every definition written out (`Main6`), the textbook definition of a central configuration (`IsCC`), and proofs that both say the same: the factor in the sentence is positive and its center is the center of mass; the sentence holds exactly when, for all positive masses, the classes of central configurations are finitely many, and exactly when the relative equilibria, the figures that turn by Newton's law, are finitely many up to similarity |
| [`SameText.lean`](SameText.lean) | both files speak of the same sentence (`rfl`) |
| [`must_fail/ZeroMasses.lean`](must_fail/ZeroMasses.lean) | a wrong use: the theorem for masses that may be zero. Lean must refuse it |

These files do not prove the theorem. They show what it says. The sentence and its definitions fill one page;
`STATEMENT6.lean` has some 660 lines, most of them proofs.

```
lake exe cache get                        # the compiled Mathlib
lake build                                # 22 seconds after that
lake env lean must_fail/ZeroMasses.lean   # must end with an error
```

Lean needs about 7 GB of memory for it, most of it for Mathlib.
