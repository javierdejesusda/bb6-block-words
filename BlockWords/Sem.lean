import BlockWords.Machine

/-!
# Block words of 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: runs with fuel, and the machine rules

A word is a left tape without its last cell (a 1, the cell of the head).  `Goes m κ m' κ'` compares two families of
configurations over all right tapes: for `n ≤ m`, if `κ' R` runs for `n - (m - m')` steps then `κ R` runs for `n` steps.
With no fuel (`m = 0`) everything holds.  See `PROOF.md`.
-/

namespace H133770

open TM

abbrev Stp := TM.steps trans

/-- The machine makes `n` steps from `c`. -/
def Al (n : Nat) (c : Cfg St) : Prop := ∃ c', Stp n c = some c'

theorem Al.mono {n m : Nat} {c : Cfg St} (h : Al n c) (hm : m ≤ n) : Al m c := by
  obtain ⟨c', hc⟩ := h
  have e : n = m + (n - m) := by omega
  rw [e] at hc
  exact steps_le trans hc

theorem Al.zero (c : Cfg St) : Al 0 c := ⟨c, rfl⟩

theorem Al.back {s n : Nat} {c c' : Cfg St} (h : Stp s c = some c') (h' : Al (n - s) c') : Al n c := by
  by_cases hn : n ≤ s
  · exact Al.mono ⟨c', h⟩ hn
  · obtain ⟨d, hd⟩ := h'
    have e : n = s + (n - s) := by omega
    exact ⟨d, by rw [e]; exact steps_seq trans h hd⟩

/-- At least one step from `c` to `c'`. -/
def St1 (c c' : Cfg St) : Prop := ∃ s, 1 ≤ s ∧ Stp s c = some c'

theorem St1.trans {a b c : Cfg St} (h : St1 a b) (h' : St1 b c) : St1 a c := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨t, _, e'⟩ := h'
  exact ⟨s + t, by omega, steps_seq H133770.trans e e'⟩

theorem St1.of_eq {a b b' : Cfg St} (h : St1 a b) (e : b = b') : St1 a b' := e ▸ h

/-- A family of configurations over the right tape. -/
abbrev Cx := Tape → Cfg St

def Goes (m : Nat) (κ : Cx) (m' : Nat) (κ' : Cx) : Prop :=
  m' ≤ m ∧ ∀ R n, n ≤ m → Al (n - (m - m')) (κ' R) → Al n (κ R)

theorem Goes.trans {m m1 m2 : Nat} {κ κ1 κ2 : Cx} (h : Goes m κ m1 κ1) (h' : Goes m1 κ1 m2 κ2) : Goes m κ m2 κ2 := by
  refine ⟨Nat.le_trans h'.1 h.1, fun R n hn ha => ?_⟩
  have h1 := h.1
  have h2 := h'.1
  apply h.2 R n hn
  apply h'.2 R _ (by omega)
  have e : n - (m - m1) - (m1 - m2) = n - (m - m2) := by omega
  rw [e]; exact ha

theorem Goes.comp {m m' : Nat} {κ κ' : Cx} (h : Goes m κ m' κ') (ρ : Tape → Tape) :
    Goes m (fun R => κ (ρ R)) m' (fun R => κ' (ρ R)) :=
  ⟨h.1, fun R n hn ha => h.2 (ρ R) n hn ha⟩

theorem Goes.refl (m : Nat) (κ : Cx) : Goes m κ m κ :=
  ⟨Nat.le_refl _, fun R n _ ha => ha.mono (by omega)⟩

theorem Goes.eqv {m : Nat} {κ κ' : Cx} (h : ∀ R, St1 (κ R) (κ' R)) : Goes m κ m κ' := by
  refine ⟨Nat.le_refl _, fun R n _ ha => ?_⟩
  obtain ⟨s, _, e⟩ := h R
  exact Al.back e (ha.mono (by omega))

theorem Goes.dec {m : Nat} {κ κ' : Cx} (h : ∀ R, St1 (κ R) (κ' R)) : Goes m κ (m - 1) κ' := by
  refine ⟨by omega, fun R n _ ha => ?_⟩
  obtain ⟨s, _, e⟩ := h R
  exact Al.back e (ha.mono (by omega))

theorem Goes.zero {m : Nat} (κ κ' : Cx) (h : m = 0) : Goes m κ 0 κ' := by
  subst h
  refine ⟨Nat.le_refl _, fun R n hn _ => ?_⟩
  have : n = 0 := by omega
  subst this; exact Al.zero _

theorem Goes.al {m : Nat} {κ κ' : Cx} (h : Goes m κ 0 κ') (R : Tape) : Al m (κ R) :=
  h.2 R m (Nat.le_refl _) ((Al.zero _).mono (by omega))

/-! ## Tapes -/

abbrev i0 (X : Tape) : Tape := cons false X
abbrev i1 (X : Tape) : Tape := cons true X
/-- A new block of one cell. -/
abbrev S (p : Tape) : Tape := i0 (i1 p)
abbrev X0 (p : Tape) : Tape := S (S p)
abbrev X1 (p : Tape) : Tape := i1 (i1 (i1 (i1 p)))
/-- The group `1110` of a context (a pop). -/
abbrev P0 (R : Tape) : Tape := i1 (i1 (i1 (i0 R)))
/-- The clock `1010` of a frame that was just entered. -/
abbrev K0 (R : Tape) : Tape := i1 (i0 (i1 (i0 R)))

def x1n : Nat → Tape → Tape
  | 0, p => p
  | n + 1, p => X1 (x1n n p)

def x0n : Nat → Tape → Tape
  | 0, p => p
  | n + 1, p => X0 (x0n n p)

/-- `n` copies of the two cells `a b`. -/
def pw (a b : Bool) : Nat → Tape → Tape
  | 0, X => X
  | n + 1, X => cons a (cons b (pw a b n X))

theorem x1n_comm (n : Nat) (p : Tape) : x1n n (i1 p) = i1 (x1n n p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [x1n, ih]

theorem x1n_succ' (n : Nat) (p : Tape) : x1n (n + 1) p = x1n n (X1 p) := by
  simp only [x1n, x1n_comm]

theorem x1n_add (a b : Nat) (p : Tape) : x1n (a + b) p = x1n a (x1n b p) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; simp only [x1n, ih]

theorem x0n_succ' (n : Nat) (p : Tape) : x0n (n + 1) p = x0n n (X0 p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [x0n, ih]; rfl

theorem x0n_add (a b : Nat) (p : Tape) : x0n (a + b) p = x0n a (x0n b p) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; simp only [x0n, ih]

theorem pw_succ' (a b : Bool) (n : Nat) (X : Tape) : pw a b (n + 1) X = pw a b n (cons a (cons b X)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, ih]; rfl

theorem pw_add (a b : Bool) (n k : Nat) (X : Tape) : pw a b (n + k) X = pw a b n (pw a b k X) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; simp only [pw, ih]

theorem pw_rot (a b : Bool) (n : Nat) (X : Tape) : cons b (pw a b n X) = pw b a n (cons b X) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pw, ← ih]

theorem pw11 (n : Nat) (X : Tape) : pw true true (2 * n) X = x1n n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl]; simp only [pw, x1n, ih]

theorem pw11_one (n : Nat) (X : Tape) : pw true true n (i1 X) = i1 (pw true true n X) := (pw_rot true true n X).symm

/-! ## Head configurations -/

/-- In A on the last cell of the word. -/
abbrev Ast (p R : Tape) : Cfg St := ⟨p, i1 R, .A⟩
/-- In B behind the word. -/
abbrev Bst (p R : Tape) : Cfg St := ⟨i1 p, R, .B⟩
/-- In C behind the word. -/
abbrev Cst (p R : Tape) : Cfg St := ⟨i1 p, R, .C⟩

/-! ## Loops -/

theorem lp {c c' : Cfg St} (s : Nat) (h : Stp (s + 1) c = some c') : St1 c c' := ⟨s + 1, by omega, h⟩

/-- Reflexive version, for loops that may be empty. -/
def St0 (c c' : Cfg St) : Prop := ∃ s, Stp s c = some c'

theorem St1.st0 {a b : Cfg St} (h : St1 a b) : St0 a b := by obtain ⟨s, _, e⟩ := h; exact ⟨s, e⟩
theorem St0.refl (a : Cfg St) : St0 a a := ⟨0, rfl⟩
theorem St0.trans {a b c : Cfg St} (h : St0 a b) (h' : St0 b c) : St0 a c := by
  obtain ⟨s, e⟩ := h
  obtain ⟨t, e'⟩ := h'
  exact ⟨s + t, steps_seq H133770.trans e e'⟩
theorem St1.trans0 {a b c : Cfg St} (h : St1 a b) (h' : St0 b c) : St1 a c := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨t, e'⟩ := h'
  exact ⟨s + t, by omega, steps_seq H133770.trans e e'⟩
theorem St0.trans1 {a b c : Cfg St} (h : St0 a b) (h' : St1 b c) : St1 a c := by
  obtain ⟨s, e⟩ := h
  obtain ⟨t, ht, e'⟩ := h'
  exact ⟨s + t, by omega, steps_seq H133770.trans e e'⟩
theorem St0.of_eq {a b b' : Cfg St} (h : St0 a b) (e : b = b') : St0 a b' := e ▸ h

/-- A walks left over pairs of 1s. -/
theorem loopA (n : Nat) (L R : Tape) :
    St0 ⟨pw true true n L, i1 R, .A⟩ ⟨L, i1 (pw true false n R), .A⟩ := by
  induction n generalizing R with
  | zero => exact St0.refl _
  | succ n ih =>
    have h : St1 ⟨pw true true (n + 1) L, i1 R, .A⟩ ⟨pw true true n L, i1 (i1 (i0 R)), .A⟩ := lp 1 rfl
    have e := ih (i1 (i0 R))
    rw [← pw_succ'] at e
    exact h.st0.trans e

/-- B and A walk right over `(10)^n`. -/
theorem loopB (n : Nat) (L R : Tape) :
    St0 ⟨L, pw true false n R, .B⟩ ⟨pw true false n L, R, .B⟩ := by
  induction n generalizing L with
  | zero => exact St0.refl _
  | succ n ih =>
    have h : St1 ⟨L, pw true false (n + 1) R, .B⟩ ⟨i1 (i0 L), pw true false n R, .B⟩ := lp 1 rfl
    have e := ih (i1 (i0 L))
    rw [← pw_succ'] at e
    exact h.st0.trans e

/-- F, D and E walk right over `(01)^n` and fill it. -/
theorem loopF (n : Nat) (L R : Tape) :
    St0 ⟨i1 L, pw false true n R, .F⟩ ⟨pw true true n (i1 L), R, .F⟩ := by
  induction n generalizing L with
  | zero => exact St0.refl _
  | succ n ih =>
    have h : St1 ⟨i1 L, pw false true (n + 1) R, .F⟩ ⟨i1 (i1 (i1 L)), pw false true n R, .F⟩ := lp 3 rfl
    have e := ih (i1 (i1 L))
    rw [← pw_succ'] at e
    exact h.st0.trans e

/-- D walks left over 1s. -/
theorem loopD (n : Nat) (L R : Tape) : St0 ⟨x1n n L, i1 R, .D⟩ ⟨L, i1 (x1n n R), .D⟩ := by
  induction n generalizing R with
  | zero => exact St0.refl _
  | succ n ih =>
    have h : St1 ⟨x1n (n + 1) L, i1 R, .D⟩ ⟨x1n n L, i1 (X1 R), .D⟩ := lp 3 rfl
    have e := ih (X1 R)
    rw [← x1n_succ'] at e
    exact h.st0.trans e

/-! ## Frames -/

/-- The word (V, 4b+1, 1). -/
abbrev Fb (b : Nat) (V : Tape) : Tape := S (x1n b (S V))
/-- The word (V, 4b+2, 1). -/
abbrev Gb (b : Nat) (V : Tape) : Tape := S (i1 (x1n b (S V)))
/-- The word (V, 4b+3, 1). -/
abbrev Hb (b : Nat) (V : Tape) : Tape := S (i1 (i1 (x1n b (S V))))

theorem desc_f (b : Nat) (V R : Tape) : St1 (Ast (Fb (b + 1) V) R) (Ast V (K0 (x1n b (P0 R)))) := by
  have h1 : St1 (Ast (Fb (b + 1) V) R) ⟨x1n (b + 1) (S V), i1 (i1 (i0 R)), .D⟩ := lp 1 rfl
  rw [x1n_succ'] at h1
  have h2 := loopD b (X1 (S V)) (i1 (i0 R))
  have h3 : St1 (⟨X1 (S V), i1 (x1n b (i1 (i0 R))), .D⟩ : Cfg St) (Ast V (K0 (i1 (i1 (x1n b (i1 (i0 R))))))) := lp 11 rfl
  exact ((h1.trans0 h2).trans h3).of_eq (by simp only [x1n_comm])

theorem desc_g (b : Nat) (V R : Tape) : St1 (Ast (Gb b V) R) (Ast V (K0 (x1n b (i0 R)))) := by
  have h1 : St1 (Ast (Gb b V) R) ⟨i1 (x1n b (S V)), i1 (i1 (i0 R)), .D⟩ := lp 1 rfl
  rw [← x1n_comm] at h1
  have h2 := loopD b (i1 (S V)) (i1 (i0 R))
  rw [x1n_comm b (i0 R)] at h2
  have h3 : St1 (⟨i1 (S V), i1 (i1 (x1n b (i0 R))), .D⟩ : Cfg St) (Ast V (K0 (x1n b (i0 R)))) := lp 8 rfl
  exact (h1.trans0 h2).trans h3

theorem desc_h (b : Nat) (V R : Tape) : St1 (Ast (Hb b V) R) (Ast V (K0 (x1n b (i1 (i0 R))))) := by
  have h1 : St1 (Ast (Hb b V) R) ⟨i1 (i1 (x1n b (S V))), i1 (i1 (i0 R)), .D⟩ := lp 1 rfl
  rw [← x1n_comm, ← x1n_comm] at h1
  have h2 := loopD b (i1 (i1 (S V))) (i1 (i0 R))
  have h3 : St1 (⟨i1 (i1 (S V)), i1 (x1n b (i1 (i0 R))), .D⟩ : Cfg St) (Ast V (K0 (x1n b (i1 (i0 R))))) := lp 9 rfl
  exact (h1.trans0 h2).trans h3

theorem r_tick (V Y : Tape) : St1 (Bst V (K0 Y)) (Bst (X0 V) Y) := lp 3 rfl
theorem r_step (p Y : Tape) : St1 (Bst (S p) (X1 Y)) (Ast (S (X1 p)) Y) := lp 8 rfl
theorem r_pop (p Y : Tape) : St1 (Bst (S p) (P0 Y)) (Bst (S (X1 p)) Y) := lp 9 rfl
theorem r_b0 (p Y : Tape) : St1 (Bst p (i0 Y)) (Cst (i1 p) Y) := lp 0 rfl
theorem r_c1 (p Y : Tape) : St1 (Cst (i1 (S p)) (i1 Y)) (Bst (S (i1 p)) (i1 Y)) := lp 5 rfl
theorem r_c0 (p Y : Tape) : St1 (Cst (i1 (S p)) (i0 Y)) (Ast (X1 p) Y) := lp 5 rfl
theorem r_b10 (p Y : Tape) : St1 (Bst p (i1 (i0 Y))) (Bst (S p) Y) := lp 1 rfl
theorem r_d0 (V Y : Tape) : St1 (Ast (X0 V) Y) (Bst (X1 V) Y) := lp 6 rfl
theorem r_d1 (V Y : Tape) : St1 (Ast (X1 V) Y) (Ast V (K0 Y)) := lp 3 rfl

/-- The context of the real run: a step for ever. -/
abbrev Rt : Tape := K0 blank

theorem r_root (p : Tape) : St1 (Bst (S p) Rt) (Ast (S (X1 p)) Rt) := by
  refine ⟨37, by omega, ?_⟩
  refine congrArg some ?_
  refine congr (congr (congrArg Cfg.mk rfl) ?_) rfl
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> rfl

/-- (1, 1) ticks to (4), and (4) to (1, 1, 1). -/
theorem r_s1 (Y : Tape) : St1 (Ast (S blank) (i1 Y)) (Bst (i1 (i1 (i1 blank))) (i1 Y)) := by
  refine (lp 6 rfl : St1 (Ast (S blank) (i1 Y)) ⟨X1 (tail blank), i1 Y, .B⟩).of_eq rfl
theorem r_s2 (Y : Tape) : St1 (Ast (i1 (i1 (i1 blank))) (i1 Y)) (Bst (X0 blank) (i1 Y)) := by
  exact lp 8 rfl

/-- After the walk of F: A walks left over the new block and B walks right again. -/
theorem hit_back (n j : Nat) (L0 L1 Y : Tape) (h : j ≤ n + 1)
    (h2 : ∀ X, St1 (⟨L0, i1 X, .A⟩ : Cfg St) ⟨L1, i1 (i0 X), .B⟩) :
    St1 ⟨pw true true n L0, i1 Y, .A⟩ ⟨pw true false j L1, pw true false (n + 1 - j) Y, .B⟩ := by
  have h1 := loopA n L0 Y
  have h3 := loopB j L1 (pw true false (n + 1 - j) Y)
  rw [← pw_add, show j + (n + 1 - j) = n + 1 by omega] at h3
  exact (h1.trans1 (h2 _)).trans0 h3

theorem hit_mid (n : Nat) (L Y : Tape) :
    St1 ⟨i1 (i1 L), pw false true n (i0 (i1 (i1 (i1 Y)))), .F⟩ ⟨pw true true (n + 2) (i1 L), i1 Y, .A⟩ := by
  have h3 := loopF n (i1 L) (i0 (i1 (i1 (i1 Y))))
  rw [pw11_one] at h3
  have h4 : St1 (⟨i1 (pw true true n (i1 L)), i0 (i1 (i1 (i1 Y))), .F⟩ : Cfg St)
      ⟨pw true true (n + 2) (i1 L), i1 Y, .A⟩ := lp 4 rfl
  exact h3.trans1 h4

theorem hit_open (n : Nat) (R : Tape) :
    St1 (⟨blank, i1 (pw true false n R), .A⟩ : Cfg St) ⟨i1 (i1 blank), pw false true n (i0 R), .F⟩ := by
  have h2 : St1 (⟨blank, i1 (pw true false n R), .A⟩ : Cfg St) ⟨i1 (i1 blank), i0 (pw true false n R), .F⟩ := lp 3 rfl
  rw [i0, pw_rot] at h2
  exact h2

/-- The overflow word (2k+1) in front of `1010 (10)^i 111`. -/
theorem hit_one (k i : Nat) (Y : Tape) :
    St1 (Ast (pw true true k blank) (K0 (pw true false i (i1 (i1 (i1 Y))))))
      (Bst (pw false true (k + 3) blank) (K0 (pw true false i Y))) := by
  have h1 := loopA k blank (pw true false (i + 2) (i1 (i1 (i1 Y))))
  rw [← pw_add] at h1
  have h2 := (h1.trans1 (hit_open _ _)).trans (hit_mid _ _ _)
  have h3 := h2.trans (hit_back (k + (i + 2) + 2) (k + 3) (i1 blank) (i1 blank) Y (by omega) (fun X => lp 2 rfl))
  rw [show k + (i + 2) + 2 + 1 - (k + 3) = i + 2 by omega, ← pw_rot false true (k + 3) blank] at h3
  exact h3

/-- The overflow word (2k+1, 2, 1) in front of `1010 (10)^i 111`. -/
theorem hit_two (k i : Nat) (Y : Tape) :
    St1 (Ast (Gb 0 (pw true true k blank)) (K0 (pw true false i (i1 (i1 (i1 Y))))))
      (Bst (X0 (pw true true (k + 3) blank)) (K0 (pw true false i Y))) := by
  have h0 : St1 (Ast (Gb 0 (pw true true k blank)) (K0 (pw true false i (i1 (i1 (i1 Y))))))
      ⟨pw true true k blank, i1 (pw true false 2 (i0 (pw true false (i + 2) (i1 (i1 (i1 Y)))))), .A⟩ := lp 10 rfl
  have h1 := loopA k blank (pw true false 2 (i0 (pw true false (i + 2) (i1 (i1 (i1 Y))))))
  rw [← pw_add] at h1
  have h2 := (h0.trans0 h1).trans (hit_open _ _)
  have h3 := h2.trans0 (loopF (k + 2) (i1 blank) (i0 (i0 (pw true false (i + 2) (i1 (i1 (i1 Y)))))))
  have h4 : St1 (⟨pw true true (k + 2) (i1 (i1 blank)), i0 (i0 (pw true false (i + 2) (i1 (i1 (i1 Y))))), .F⟩ : Cfg St)
      ⟨i1 (i1 (i0 (pw true true (k + 3) blank))), i0 (pw true false (i + 1) (i1 (i1 (i1 Y)))), .F⟩ := by
    rw [← pw_succ']; exact lp 2 rfl
  rw [show i0 (pw true false (i + 1) (i1 (i1 (i1 Y)))) = pw false true (i + 1) (i0 (i1 (i1 (i1 Y)))) from
    pw_rot true false (i + 1) _] at h4
  have h5 := (h3.trans h4).trans (hit_mid _ _ _)
  have h6 := h5.trans (hit_back (i + 1 + 2) 2 (i1 (i0 (pw true true (k + 3) blank))) (i1 (pw true true (k + 3) blank)) Y
    (by omega) (fun X => lp 2 rfl))
  exact h6

end H133770
