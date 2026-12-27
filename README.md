# Two BB(6) holdouts that never halt

Started on blank tape in state A, these six-state, two-symbol Turing machines never halt:

1. `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` (bbchallenge 133770)
2. `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`, the same table started in state B, with the states renamed B, C, D, E, F, A to A, B, C, D, E, F

Both are proved in Lean 4.37.0 without Mathlib. Both are on the bbchallenge list of 465 holdouts of 25 December 2026. This
settles two machines, not BB(6).

## What to read, what to trust

- **The statement** is `Challenge.lean`, about 55 lines. It defines a machine by its standard text, a tape on the integers, one step, and halting (the table has no entry for the current state and symbol). The two theorems at its end have `sorry` as proof; `Solution.lean` proves them.
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. The 527 and 62 start steps are evaluated by the kernel (`decide +kernel`).
- **Comparator**: `lake comparator --paranoid` confirms that `Solution.lean` proves exactly the statements of `Challenge.lean` with these axioms, and replays the proof in every kernel that comes with Lean 4.37.0.

## Check it

With Lean 4.37.0 (`elan` reads `lean-toolchain`) and `bubblewrap` on Linux:

```
bash check.sh                 # clean copy, comparator, all kernels, axioms
bash check.sh --no-sandbox    # the same without bubblewrap
```

## The idea

Left of the head the tape is a word of blocks of 1s. Such a word acts on whatever is right of it like a counter: the head
enters, and comes out again with the word changed by one tick. If nothing special happens, a block of `4b + 1` cells
(`b >= 1`) over a shorter word `V` needs `2^(b-1)` ticks of `V`. Only one thing can go wrong: a "hit", when the leftmost part of the word overflows. A hit is safe
if the cells right of the word have the right form.

The proof carries a timetable of the first two hits of a word and shows that they always fall where they are safe. The
timetable is a statement about the steps that are left, not a claim that the machine really reaches each hit. After that
either the block closes, or a new word is born that is again a row of binary digits behind a small root, with a known first
hit. So the class of words is closed. The induction is on the number of steps that are left, and inside it on the number of
digits. In the real run the tape right of the head is `1010` and then 0s, which starts the next round for ever.

`PROOF.md` is an outline of the argument with its cases and constants, and says which Lean file proves which part.

## Files

| File | Content |
| --- | --- |
| `Challenge.lean` | the statement |
| `Solution.lean` | the same definitions, the link to the proof, the two theorems |
| `BlockWords/Machine.lean` | tapes, steps, the table |
| `BlockWords/Sem.lean` | runs with a bound on the number of steps, words, all machine rules |
| `BlockWords/Frames.lean` | one block over a word: no hit, one hit, two hits |
| `BlockWords/Sched.lean` | digits, the times of the hits |
| `BlockWords/Class.lean` | the induction over all words of the class |
| `BlockWords/Main.lean` | the start from blank tape, the result |

## Acknowledgments

The work started from the public notes on this machine in
[busy-beaver-explorer](https://github.com/fractal-geometry-explorer/busy-beaver-explorer). Machine names and the holdout
list are from [bbchallenge](https://bbchallenge.org).

AI assistance was used.

## License

Copyright 2026 Javier De Jesus. Licensed under the Apache License, Version 2.0; see `LICENSE`.
