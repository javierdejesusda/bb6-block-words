# The proof: block words never halt

This is a compact outline: it names the cases and the constants, but not every estimate. The complete proof is the Lean code; the last section says which
file proves which part. The machine is 133770, `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`; the second machine is the same
table started in state B.

## What the rules mean: runs with fuel

The rules of single words below are of two kinds.

- **Machine rules** (section "Words and contexts") are real runs: from the first configuration the machine reaches the second one, for every tape around it.
- **Ticks, hits and everything built from them** are statements with fuel m, a number of machine steps. "From X with fuel m to Y with fuel m'" (m' <= m) means: for every n <= m, if Y runs for n - (m - m') steps without a halt, then X runs for n steps without a halt. This does not say that X reaches Y. With fuel 0 it holds for any X and Y, and this is intended: the proof never has to show that a word really reaches its next hit, only that X is safe for as long as Y is. The words "ticks to", "hits at" and "is born" in this text are short for such statements.

The end result is about real runs again: for every m the start configuration runs for m steps, so the machine never halts.

## Words and contexts

- A word is a left tape that ends in a 1. (a, b, c) is the word with blocks of a, b and c 1s from left to right, with one 0 between two blocks. p stands for a word without its last cell; its cells are listed from right to left, nearest to the head first. s p = 0 1 p (one more block, of length 1), o p = 1 p (the last block is one longer), x1 p = 1111 p (digit 1), x0 p = s (s p) (digit 0). The two roots are R1 = blank, the word (1), and R0 = s blank, the word (1, 1).
- dig k v U (0 <= v < 2^k) = U with the k binary digits of v behind it, the lowest digit nearest to the head.
- Tick, V to V': from A(V, 1 R) to B(V', 1 R), for every R. If V ticks to V', then x0 V ticks to x1 V, and x1 V ticks to x0 V'. tick(p) is the word after one tick of p.
- Hit, Z to W: Z is an overflow word, (2k + 1) or (2k + 1, 2, 4d + 1). A tick of Z does not work in front of every tape, but it does in front of 1010 (10)^i 111: from A(Z, 1010 (10)^i 111 R) to B(W, 1010 (10)^i R), for every i and R. Three cells of the context are used up. In front of another context the machine can halt: A on the word (5) in front of 1010 000.. reaches E on a 0 after 26 steps. So the proof has to show that every hit falls in front of 111; this is what the times below are for.
- f b V = s (x1^b (s V)), g b V = s (o (x1^b (s V))), h b V = s (o (o (x1^b (s V)))): the words (V, q, 1) with q = 4b + 1, 4b + 2, 4b + 3.
- A(p, R): state A, the head is on the last cell of the word (the 1 that p leaves out), R begins right of the head. B(p, R) and C(p, R): the head has left the word and is on the first cell of R.
- A run is a base V in front of a context; it goes through the words f i V, g (i - 1) V and h (i - 2) V with growing index i (the frames of the next section). Index i of the run is B(f i V, R) (no hit so far), B(g (i - 1) V, R) (one hit) or B(h (i - 2) V, R) (two hits, the second one late, see (G1) and (F2)). A new base W starts with B(x0 W, R).
- **Contexts are lists of groups.** 1111 is a step: B(s p, 1111 R) -> A(s (x1 p), R) (next frame). 1110 is a pop: B(s p, 1110 R) -> B(s (x1 p), R) (index + 1 for free). The root context 1010 0.. is a step for ever: B(s p, root) -> A(s (x1 p), root).
- Blank tape: after 527 steps B(x0 (x1 (s (dig 4 1 R1))), root). Started in state B (the second machine): after 62 steps B(x0 p, root), where p is the word (4), and this base hits at tick 3, as (5).

## Frames

A frame is one of the words f b V, g b V, h b V over a base V. V t is the base after t ticks, T its age when the frame is entered, V' the base when the frame is left, L the number of the group where a new base is born. The rules for f b need b >= 1: f 0 V = x0 V is a digit, not a frame.

- (F0) No hit: f b: 2^(b-1) ticks, B(f b V'); g b: 2^b ticks, C(o (f b V')), in front of a 1: B(g b V'); h b: 2^b ticks, B(s (f b V')) = new base x1^b (s V') (push).
- (F1) f b, one hit, not at the first tick (so b >= 2): B(g (b-1) V') after 2^(b-1) ticks. At the first tick: f b behaves as g (b-1): C(o (f (b-1) V')).
- (G1) g b, b >= 1, one hit at offset t (for b = 0 a hit at t = 0 means that the word is itself an overflow word): t = 0: push of x1^(b-1) (s V') after 2^(b-1) ticks. 1 <= t <= 2^(b-1): call A(x1^b (s V'), R) after 2^b ticks: new base x0^(b-1) (tick(s V')). t > 2^(b-1): late, B(h (b-1) V') after 2^b ticks.
- (F2) f b, two hits (so b >= 2): late, B(h (b-2) V') after 2^(b-1) ticks; or a new base x1^(L-2) (s V') or x0^(L-2) (tick(s V')), 2 <= L <= b, in front of b - L groups and R. Age of V' at most T + 2^(b-1). The late cases of (G1) and (F2), and the births in (F2), need a 1 as the next cell on the right; every context here starts with 1.

## (Sp): the hits of the words s (dig k v R)

0 <= v < 2^k, and R = R0 with v < 15/16 2^k if k >= 4, or R = R1 with v < 2^(k-1) if k > 0. These are the class words. Claim, with l = k: X = s (dig k v R) first hits at tick x >= 2 at a word z with

| form | z | bounds | next hit after | then the base is |
| --- | --- | --- | --- | --- |
| one A | (4A - 3) | x + 2^l <= 2 * 2^A, x >= 2^(A-2) + 1 | 2^(A+2) | R0 with A + 2 digits |
| two 1, n, d | (4n + 1, 2, 4d + 1), A = n + d + 2 | x + 2^l <= 2^A, d + 4 <= A | 2^(d+1) | R1 with A + 2 digits |
| two 3, n, d | (4n + 3, 2, 4d + 1), A = n + d + 2 | x + 2^l <= 2^A, d + 4 <= A | 2^(d+1) | R0 with A + 2 digits |

and A >= l + 2. Sp l s X: the same with x + s for x (s ticks have gone already); here X may be the hit word itself (x = 1). For the class words with s = 0 the claim x >= 2 is part of the induction (`Sp1` in Lean).

## The induction

Notation: y1 < y2 are the ticks of the first two hits of the base V, counted from 1. t1 = y1 - 1 and t2 = y2 - 1 are the ages at which they fall, so the hit words are V t1 and V t2. After the second hit the base is a row of digits: V (t2 + 1 + v) = dig (A + 2) v R' for 0 <= v < 2^(A+2), with the root R' of the table. In (RUN), v is this number at the birth of the new base.

The induction is on the fuel m = number of machine steps. All relations are "for n <= m: if the end state runs n - (m - m') steps, the start state runs n steps"; at fuel 0 everything is true, so no word has to be shown to hit (see the section about fuel).

1. **Digits.** Sp l s X gives Sp (l + e) s for x0^e X and x1^e X (A and d also grow by e): x0^e X hits at 2^e x, for s <= 1; x1^e X at 2^e (x - 1) + 1, for s = 0. For one digit 0 more ticks may have gone: Sp l s X with s <= 1 gives Sp l' q (x0 X) for l' < l and 1 <= q <= 2^l; (XM) uses this.
2. **(RUN)** Base W with Sp l s, s <= 1, in front of D <= l arbitrary groups, then only steps. At index i and age T: T + s <= 2^i <= T + 2^D (a pop at index i < D loses 2^i ticks, so all pops together lose less than 2^D). By A >= l + 2:
   - Form one: 2^D <= 2^l <= 2^(A-2), so there is no hit inside the first D groups, y1 and y2 = y1 + G, G = 2^(A+2), are in different steps, and y2 is in the g-step of length G at offset between 1 and G/2: a call, v + 1 <= G - 2^(A-2), that is v < 15/16 G.
   - Form two: a step that starts at T <= y2 has 2^i <= T + 2^D < 2^(A+1) (y2 - y1 = 2^(d+1) <= 2^(A-3)), so 2^i <= 2^A because it is a power of 2, and v + 1 <= 3/2 2^A < 2^(A+1).
   - The new base is Q = s (dig (A+2) v R') with L - 2 digits: Sp (A + L), and it has at most A + L groups before the steps: (RUN) again with less fuel.
3. **(XM)** Let a >= 1 (a >= 2 for h). A word X = f a (V T) (or g (a-1), h (a-2)) ticks as the frame f a: N = 2^(a-1) base ticks each (h (a-2): 2^(a-2) base ticks, and it always pushes a new base). The same cases give the hit of X: a = 1: at the second hit of V, z = (z2, 2, 1), where z2 = V t2 is one block (4n + 1) or (4n + 3) with n >= A, n >= 2 and t2 + 1 + 2 * 2^A <= 4 * 2^n. a >= 2: X becomes Q with a - 1 digits behind it, or a run in front of a - L groups that ends in such a word: (RUN), then (XM), less fuel. The number s of ticks that X has made before is bounded as in the list at the end of this text.
4. **Class words**, by induction on k. k = 0: s R0 = (1, 1, 1) reaches (5) after 1 tick, s R1 = (1, 1) after 3, through (4) and (1, 1, 1). Else strip the last digits: 0: digits; 0 1^a: f a y, y = s (dig (k-1-a) ..): the first tick is (RUN) with T = 1, s = 0, D = 0 in front of a - 1 steps and one pop 1110, then (XM). Only ones: R0 and a <= 3: f a (R1), the first tick is a hit, then (XM) with A = 1.
5. **Real run**: the root context is a step for ever, so for every m (RUN) can be used in front of m steps with fuel m. The fuel ends first, so the start configuration runs for m steps, for every m: the machine never halts.

The order of the induction: every tick of a base costs fuel, so every new base and every further use of (XM) inside (XM) has less fuel. The case "only ones" of the class words uses (XM) with the same fuel; this is no circle, because (XM) uses the class words only with less fuel. With the same fuel, (RUN) goes down in the number of groups and steps that are left, and the class words in the number of digits.

## Lean

The files are in `BlockWords/`, except the last one. In order:

- `Machine.lean`: tapes as streams of cells, steps, the table, runs on finite lists for the start.
- `Sem.lean`: `Al` (n steps can be made), `Goes` (families of configurations with fuel), words, all machine rules.
- `Frames.lean`: ticks `TK`, hits `HT`; (F0), (F1), (G1), (F2) as `frame_*`, new bases as `Born`.
- `Sched.lean`: digits, forms `Fm` and bounds `Bd` of (Sp), `Sp` and `Sp1`, the digit lemmas; `sched` continues a base over its first two hits (`Bas`), `Rad` says in which step of a run the second hit falls.
- `Class.lean`: `frm` (one frame: it closes, or a new base is born, or the word is the overflow word), `birth` (a new base has a known hit again), `run` = (RUN), `xm` = (XM), `cl` = (Sp) for all class words.
- `Main.lean`: the starts (527 and 62 steps), `run` in front of the root context, `not_halts`, `not_halts_B`.
- `Solution.lean`: a plain definition of a machine given by its text (tape on the integers, program read from the standard text, halting = no entry), the same as in `Challenge.lean`, and `never_halts`, `never_halts_relative` for it.

The Lean proof differs from the outline in some places, each time because it is simpler:

- (RUN) and (XM) use one lemma for a frame, `frm`; the form of the overflow word matters only in `sched` and `Rad`, afterwards only its weight A, the root R0 or R1 and the ages t1 < t2 are used.
- Every run starts at base age 0; the first tick of a class word is made before (`cl_frame`).
- The number s of ticks of a frame word is bounded by s <= T + 2^A (index 1) and 2 s <= min(T, t2 + 2) + 2^A (larger index).
- The age of a new base is at most t2 + 2^(A+1), or it comes from the call in the g-frame of length 2^(A+2) (`Call`); both give a good word.
- What is behind a run is a parameter (`Ex`); for the real run there is nothing behind it, because the fuel ends first.
