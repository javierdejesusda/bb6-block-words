import BlockWords.Frames

/-!
# Hit forms, digits and the schedule of a base

`Sp l s m X`: with fuel `m`, the word `X` ticks normally until it is one of the overflow words `Fm.word`, at a time within
the bounds `Bd` of `PROOF.md` ((Sp)).  `sched` continues the base over its first two hits (`Bas`), and `Rad` says in which
step of a run the second hit falls.
-/

namespace H133770

open TM

/-! ## Ticks and hits of words with digits -/

theorem TK.d0 (V : Tape) (m : Nat) : TK (X0 V) m (X1 V) (m - 1) :=
  ⟨Nat.le_refl _, Goes.dec fun R => r_d0 V (i1 R)⟩

theorem TK.d1 {V V' : Tape} {m m' : Nat} (h : TK V m V' m') : TK (X1 V) m (X0 V') m' :=
  ⟨h.1, ((Goes.eqv fun R => r_d1 V (i1 R)).trans (h.2.comp fun R => i0 (i1 (i0 (i1 R))))).trans
    (Goes.eqv fun R => r_tick V' (i1 R))⟩

theorem HT.d1 {Z W : Tape} {m m' : Nat} (h : HT Z m W m') : HT (X1 Z) m (X0 W) m' :=
  ⟨h.1, fun i => ((Goes.eqv fun R => r_d1 Z (K0 (pw true false i (i1 (i1 (i1 R)))))).trans (h.2 (i + 2))).trans
    (Goes.eqv fun R => r_tick W (K0 (pw true false i R)))⟩

theorem HT.dn {Z W : Tape} {m m' : Nat} (h : HT Z m W m') (d : Nat) : HT (x1n d Z) m (x0n d W) m' := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.d1

/-- A path of ordinary ticks, with any fuel. -/
def Fr (P : Nat → Tape) (n : Nat) : Prop := ∀ t, t < n → ∀ m, TK (P t) m (P (t + 1)) (m - 1)

/-- One more digit: two ticks for one. -/
def D1 (P : Nat → Tape) (j : Nat) : Tape := if j % 2 = 0 then X0 (P (j / 2)) else X1 (P (j / 2))

def Dn : Nat → (Nat → Tape) → Nat → Tape
  | 0, P => P
  | k + 1, P => D1 (Dn k P)

/-- `U` with the `k` binary digits of `v` behind it. -/
def dig (k v : Nat) (U : Tape) : Tape := Dn k (fun _ => U) v

theorem D1_even (P : Nat → Tape) (j : Nat) : D1 P (2 * j) = X0 (P j) := by
  unfold D1
  rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]

theorem D1_odd (P : Nat → Tape) (j : Nat) : D1 P (2 * j + 1) = X1 (P j) := by
  unfold D1
  rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

theorem Fr.d1 {P : Nat → Tape} {n : Nat} (h : Fr P n) : Fr (D1 P) (2 * n + 1) := by
  intro t ht m
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · obtain ⟨j, rfl⟩ : ∃ j, t = 2 * j := ⟨t / 2, by omega⟩
    rw [D1_even, D1_odd]; exact TK.d0 _ _
  · obtain ⟨j, rfl⟩ : ∃ j, t = 2 * j + 1 := ⟨t / 2, by omega⟩
    rw [D1_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, D1_even]
    exact (h j (by omega) m).d1

theorem Fr.dn {P : Nat → Tape} {n : Nat} (h : Fr P n) (k : Nat) : Fr (Dn k P) (2 ^ k * (n + 1) - 1) := by
  induction k with
  | zero => simpa [Dn] using h
  | succ k ih =>
    have p : 0 < 2 ^ k * (n + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    have e : 2 ^ (k + 1) * (n + 1) - 1 = 2 * (2 ^ k * (n + 1) - 1) + 1 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]; omega
    rw [e]; exact ih.d1

theorem Dn_lo (P : Nat → Tape) (k j : Nat) : Dn k P (2 ^ k * j) = x0n k (P j) := by
  induction k with
  | zero => simp [Dn, x0n]
  | succ k ih =>
    rw [show 2 ^ (k + 1) * j = 2 * (2 ^ k * j) by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]]
    simp only [Dn, D1_even, ih, x0n]

theorem Dn_hi (P : Nat → Tape) (k j : Nat) : Dn k P (2 ^ k * (j + 1) - 1) = x1n k (P j) := by
  induction k with
  | zero => simp [Dn, x1n]
  | succ k ih =>
    have p : 0 < 2 ^ k * (j + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    rw [show 2 ^ (k + 1) * (j + 1) - 1 = 2 * (2 ^ k * (j + 1) - 1) + 1 by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]; omega]
    simp only [Dn, D1_odd, ih, x1n]

theorem Dn_dig (P : Nat → Tape) (k : Nat) : ∀ v, v < 2 ^ k → Dn k P v = dig k v (P 0) := by
  induction k with
  | zero => intro v hv; have : v = 0 := by simpa using hv
            subst this; rfl
  | succ k ih =>
    intro v hv
    rw [Nat.pow_succ] at hv
    simp only [dig, Dn, D1]
    rw [ih (v / 2) (by omega)]; rfl

theorem dig_even (k v : Nat) (U : Tape) : dig (k + 1) (2 * v) U = X0 (dig k v U) := D1_even _ v
theorem dig_odd (k v : Nat) (U : Tape) : dig (k + 1) (2 * v + 1) U = X1 (dig k v U) := D1_odd _ v

/-! ## The forms of an overflow word -/

/-- `one a` = (4a+1); `two b k d` = (4k+1 or 4k+3, 2, 4d+1). -/
inductive Fm where
  | one (a : Nat)
  | two (b : Bool) (k d : Nat)

/-- (4k+1) or (4k+3). -/
def bk : Bool → Nat → Tape
  | false, k => x1n k blank
  | true, k => i1 (i1 (x1n k blank))

def Fm.word : Fm → Tape
  | .one a => x1n a blank
  | .two b k d => x1n d (Gb 0 (bk b k))

/-- The weight A of the overflow word. -/
def Fm.A : Fm → Nat
  | .one a => a + 1
  | .two _ k d => k + d + 2

/-- The ticks from this hit to the next one. -/
def Fm.gap : Fm → Nat
  | .one a => 2 ^ (a + 3)
  | .two _ _ d => 2 ^ (d + 1)

/-- The root of the base after the second hit: (1, 1) or (1). -/
def Rb : Bool → Tape
  | true => S blank
  | false => blank

def Fm.rt : Fm → Bool
  | .one _ => true
  | .two b _ _ => b

/-- The bounds for a hit at tick `x`. -/
def Bd : Fm → Nat → Nat → Prop
  | .one a, l, x => l + 1 ≤ a ∧ x + 2 ^ l ≤ 4 * 2 ^ a ∧ 2 ^ a + 2 ≤ 2 * x
  | .two _ k d, l, x => l ≤ k + d ∧ x + 2 ^ l ≤ 4 * (2 ^ k * 2 ^ d) ∧ 2 ≤ k

theorem bk_pw (b : Bool) (k : Nat) : bk b k = pw true true (2 * k + b.toNat) blank := by
  cases b
  · exact (pw11 k blank).symm
  · show _ = pw true true (2 * k + 1) blank
    rw [pw, pw11]; rfl

theorem pw01_even (n : Nat) (X : Tape) : pw false true (2 * n) X = x0n n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl]; simp only [pw, x0n, ih]

/-- The hit of a one-block word. -/
theorem HT.block (b : Bool) (k m : Nat) : HT (bk b k) m (x0n (k + 1 + b.toNat) (Rb (!b))) (m - 1) := by
  refine ⟨Nat.le_refl _, fun i => ?_⟩
  rw [bk_pw]
  have e : x0n (k + 1 + b.toNat) (Rb (!b)) = pw false true (2 * k + b.toNat + 3) blank := by
    cases b
    · show x0n (k + 1) (S blank) = pw false true (2 * (k + 1) + 1) blank
      rw [pw_succ', pw01_even]
    · show x0n (k + 2) blank = pw false true (2 * (k + 2)) blank
      rw [pw01_even]
  rw [e]
  exact Goes.dec fun R => hit_one _ i R

theorem HT.pair (b : Bool) (k d m : Nat) :
    HT (x1n d (Gb 0 (bk b k))) m (x0n (d + 1) (bk (!b) (k + 1 + b.toNat))) (m - 1) := by
  have h : HT (Gb 0 (bk b k)) m (X0 (bk (!b) (k + 1 + b.toNat))) (m - 1) := by
    refine ⟨Nat.le_refl _, fun i => ?_⟩
    have e : bk (!b) (k + 1 + b.toNat) = pw true true (2 * k + b.toNat + 3) blank := by
      rw [bk_pw]; cases b <;> (congr 1)
    rw [e, bk_pw]
    exact Goes.dec fun R => hit_two _ i R
  rw [x0n_succ']
  exact h.dn d

/-! ## The path after a hit -/

/-- (1, 1), (4), (1, 1, 1), (5). -/
def P4 : Nat → Tape
  | 0 => S blank
  | 1 => i1 (i1 (i1 blank))
  | 2 => X0 blank
  | _ => X1 blank

theorem P4_fr : Fr P4 3 := by
  intro t ht m
  match t, ht with
  | 0, _ => exact ⟨Nat.le_refl _, Goes.dec fun R => r_s1 R⟩
  | 1, _ => exact ⟨Nat.le_refl _, Goes.dec fun R => r_s2 R⟩
  | 2, _ => exact TK.d0 _ _

/-! ## Less fuel, paths of ticks -/

theorem Goes.low {m k m' : Nat} {κ κ' : Cx} (h : Goes m κ m' κ') (hk : k ≤ m) : Goes k κ (k - (m - m')) κ' := by
  have h1 := h.1
  exact ⟨by omega, fun R n hn ha => h.2 R n (by omega) (ha.mono (by omega))⟩

theorem TK.low {V V' : Tape} {m k m' : Nat} (h : TK V m V' m') (hk : k ≤ m) : TK V k V' (k - (m - m')) := by
  have h1 := h.1
  exact ⟨by omega, h.2.low hk⟩

/-- `n` ticks from `X` to `Y`, with fuel `m` at the start. -/
def Pa : Nat → Nat → Tape → Tape → Prop
  | 0, _, X, Y => X = Y
  | n + 1, m, X, Y => ∃ X' m', TK X m X' m' ∧ Pa n m' X' Y

theorem Pa.low (n : Nat) : ∀ {m k : Nat} {X Y : Tape}, Pa n m X Y → k ≤ m → Pa n k X Y := by
  induction n with
  | zero => intro m k X Y h _; exact h
  | succ n ih =>
    intro m k X Y ⟨X', m', h, h'⟩ hk
    have := h.2.1
    exact ⟨X', _, h.low hk, ih h' (by omega)⟩

theorem Pa.x1 (n : Nat) : ∀ {m : Nat} {X Y : Tape}, Pa n m X Y → Pa (2 * n) m (X1 X) (X1 Y) := by
  induction n with
  | zero => intro m X Y h; exact congrArg X1 h
  | succ n ih =>
    intro m X Y ⟨X', m', h, h'⟩
    exact ⟨X0 X', m', h.d1, X1 X', m' - 1, TK.d0 _ _, ih (h'.low _ (by omega))⟩

theorem Pa.x0 {n m : Nat} {X Y : Tape} (h : Pa n m X Y) : Pa (2 * n + 1) m (X0 X) (X1 Y) :=
  ⟨X1 X, m - 1, TK.d0 _ _, (h.low _ (by omega)).x1⟩

theorem Pa.zero (n : Nat) (X Y : Tape) : Pa (n + 1) 0 X Y := by
  induction n generalizing X with
  | zero => exact ⟨Y, 0, ⟨by omega, Goes.zero _ _ rfl⟩, rfl⟩
  | succ n ih => exact ⟨Y, 0, ⟨by omega, Goes.zero _ _ rfl⟩, ih Y⟩

theorem Pa.sched (n : Nat) : ∀ {m : Nat} {X Y : Tape}, Pa n m X Y →
    ∃ V μ, V 0 = X ∧ μ 0 = m ∧ V n = Y ∧ ∀ t, t < n → OK V μ t := by
  induction n with
  | zero => intro m X Y h; exact ⟨fun _ => X, fun _ => m, rfl, rfl, h, fun t ht => by omega⟩
  | succ n ih =>
    intro m X Y ⟨X', m', h, h'⟩
    obtain ⟨V, μ, h1, h2, h3, h4⟩ := ih h'
    refine ⟨fun t => Nat.casesOn t X V, fun t => Nat.casesOn t m μ, rfl, rfl, h3, fun t ht => ?_⟩
    cases t with
    | zero => subst h1 h2; exact h
    | succ t => exact h4 t (by omega)

/-! ## `Sp`: the first hit of a word is known -/

/-- The word `X` first hits at a form `f`, within the bounds; `s` ticks have gone already. -/
def Sp (l s m : Nat) (X : Tape) : Prop := ∃ f n, Pa n m X (Fm.word f) ∧ Bd f l (n + 1 + s)

/-- The same, and `X` itself is not the hit. -/
def Sp1 (l s m : Nat) (X : Tape) : Prop := ∃ X' m', TK X m X' m' ∧ Sp l (s + 1) m' X'

theorem Sp1.sp {l s m : Nat} {X : Tape} (h : Sp1 l s m X) : Sp l s m X := by
  obtain ⟨X', m', h, f, n, h1, h2⟩ := h
  exact ⟨f, n + 1, ⟨X', m', h, h1⟩, by rw [show n + 1 + 1 + s = n + 1 + (s + 1) by omega]; exact h2⟩

/-- The same form with one more digit 1. -/
def Fm.up : Fm → Fm
  | .one a => .one (a + 1)
  | .two b k d => .two b k (d + 1)

theorem Fm.up_word (f : Fm) : f.up.word = X1 f.word := by cases f <;> rfl

theorem pow_mid (k d : Nat) : 2 ^ k * 2 ^ (d + 1) = 2 * (2 ^ k * 2 ^ d) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

theorem Bd.up {f : Fm} {l x y : Nat} (h : Bd f l x) (h1 : y ≤ 2 * x) (h2 : 2 * x ≤ y + 1) : Bd f.up (l + 1) y := by
  cases f with
  | one a =>
    obtain ⟨a1, a2, a3⟩ := h
    refine ⟨by omega, ?_, ?_⟩ <;> simp only [Nat.pow_succ] <;> omega
  | two b k d =>
    obtain ⟨a1, a2, a3⟩ := h
    refine ⟨by omega, ?_, a3⟩
    rw [pow_mid, Nat.pow_succ]; omega

theorem Sp.x1 {l m : Nat} {X : Tape} (h : Sp l 0 m X) : Sp (l + 1) 0 m (X1 X) := by
  obtain ⟨f, n, h1, h2⟩ := h
  exact ⟨f.up, 2 * n, by rw [f.up_word]; exact h1.x1, h2.up (by omega) (by omega)⟩

theorem Sp.x0 {l s m : Nat} {X : Tape} (h : Sp l s m X) (hs : s ≤ 1) : Sp (l + 1) s m (X0 X) := by
  obtain ⟨f, n, h1, h2⟩ := h
  exact ⟨f.up, 2 * n + 1, by rw [f.up_word]; exact h1.x0, h2.up (by omega) (by omega)⟩

theorem Sp1.x0 {l m : Nat} {X : Tape} (h : Sp1 l 0 m X) : Sp1 (l + 1) 0 m (X0 X) := by
  obtain ⟨f, n, h1, h2⟩ := h.sp
  exact ⟨X1 X, m - 1, TK.d0 _ _, f.up, 2 * n, by rw [f.up_word]; exact (h1.low _ (by omega)).x1,
    h2.up (by omega) (by omega)⟩

theorem Sp.x1n {l m : Nat} {X : Tape} (h : Sp l 0 m X) (e : Nat) : Sp (l + e) 0 m (x1n e X) := by
  induction e with
  | zero => exact h
  | succ e ih => exact ih.x1

theorem Sp.x0n {l s m : Nat} {X : Tape} (h : Sp l s m X) (hs : s ≤ 1) (e : Nat) : Sp (l + e) s m (x0n e X) := by
  induction e with
  | zero => exact h
  | succ e ih => exact ih.x0 hs

theorem TK.dn {V V' : Tape} {m m' : Nat} (h : TK V m V' m') (e : Nat) : TK (x1n e V) m (x0n e V') m' := by
  induction e with
  | zero => exact h
  | succ e ih => exact ih.d1

/-- The digit word `X0 X` with any number `q` of ticks that have gone. -/
theorem Sp.x0_free {l s m lam q : Nat} {X : Tape} (h : Sp l s m X) (hs : s ≤ 1) (h1 : lam + 1 ≤ l) (h2 : 1 ≤ q)
    (h3 : q ≤ 2 ^ l) : Sp lam q m (X0 X) := by
  obtain ⟨f, n, g1, g2⟩ := h
  refine ⟨f.up, 2 * n + 1, by rw [f.up_word]; exact g1.x0, ?_⟩
  have p : 2 ^ (lam + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) h1
  rw [Nat.pow_succ] at p
  cases f with
  | one a =>
    obtain ⟨a1, a2, a3⟩ := g2
    refine ⟨by omega, ?_, ?_⟩ <;> simp only [Nat.pow_succ] <;> omega
  | two b k d =>
    obtain ⟨a1, a2, a3⟩ := g2
    refine ⟨by omega, ?_, a3⟩
    rw [pow_mid]; omega

theorem Sp.zero (l s : Nat) (X : Tape) : Sp l s 0 X := by
  have p1 : l + s < 2 ^ (l + s) := Nat.lt_two_pow_self
  have p2 : 2 ^ l ≤ 2 ^ (l + s) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 * 2 ^ (l + s) = n + 1 := ⟨2 * 2 ^ (l + s) - 1, by omega⟩
  refine ⟨.one (l + s + 1), n + 1, Pa.zero _ _ _, by omega, ?_, ?_⟩ <;> simp only [Nat.pow_succ] <;> omega

/-! ## The base over its first two hits -/

/-- A base with hits at the ages `t1 < t2`; after the second hit it is a counter with `A + 2` digits. -/
structure Bas (V : Nat → Tape) (μ : Nat → Nat) (t1 t2 A : Nat) (r : Bool) : Prop where
  lt : t1 < t2
  h1 : HI V μ t1
  h2 : HI V μ t2
  ok : ∀ t, t < t2 + 2 ^ (A + 2) → t ≠ t1 → t ≠ t2 → OK V μ t
  dg : ∀ v, v < 2 ^ (A + 2) → V (t2 + 1 + v) = dig (A + 2) v (Rb r)
  w2 : ∃ b k, V t2 = bk b k ∧ A ≤ k ∧ 2 ≤ k ∧ t2 + 1 + 2 * 2 ^ A ≤ 4 * 2 ^ k
  up : t2 + 1 ≤ 6 * 2 ^ A
  pos : 1 ≤ A

theorem Bas.dec {V μ t1 t2 A r} (B : Bas V μ t1 t2 A r) (t : Nat) (h : t < t2 + 2 ^ (A + 2)) : μ (t + 1) ≤ μ t - 1 := by
  by_cases e1 : t = t1
  · subst e1; exact B.h1.1
  by_cases e2 : t = t2
  · subst e2; exact B.h2.1
  exact (B.ok t h e1 e2).1

/-- Every tick costs fuel. -/
theorem Bas.mu {V μ t1 t2 A r} (B : Bas V μ t1 t2 A r) (T d : Nat) (h : T + d + 1 ≤ t2 + 2 ^ (A + 2)) :
    μ (T + d + 1) ≤ μ T - 1 := by
  induction d with
  | zero => exact B.dec T (by omega)
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := B.dec (T + d + 1) (by omega)
    exact Nat.le_trans h2 (by omega)

theorem glue {V0 : Nat → Tape} {μ0 : Nat → Nat} {P1 P2 : Nat → Tape} {n g N : Nat} (h0 : ∀ t, t < n → OK V0 μ0 t)
    (a1 : ∀ m, HT (V0 n) m (P1 0) (m - 1)) (f1 : Fr P1 g) (a2 : ∀ m, HT (P1 g) m (P2 0) (m - 1)) (f2 : Fr P2 N) :
    ∃ V μ, V 0 = V0 0 ∧ μ 0 = μ0 0 ∧ HI V μ n ∧ HI V μ (n + (g + 1)) ∧
      (∀ t, t < n + (g + 1) + (N + 1) → t ≠ n → t ≠ n + (g + 1) → OK V μ t) ∧ V (n + (g + 1)) = P1 g ∧
      ∀ v, V (n + (g + 1) + 1 + v) = P2 v := by
  let V : Nat → Tape := fun t => if t ≤ n then V0 t else if t ≤ n + (g + 1) then P1 (t - n - 1) else P2 (t - n - g - 2)
  let μ : Nat → Nat := fun t => if t ≤ n then μ0 t else μ0 n - (t - n)
  have v0 : ∀ t, t ≤ n → V t = V0 t := fun t h => by simp only [V, ite_eq_left h]
  have v1 : ∀ j, j ≤ g → V (n + 1 + j) = P1 j := fun j h => by
    simp only [V]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show n + 1 + j - n - 1 = j by omega]
  have v2 : ∀ j, V (n + (g + 1) + 1 + j) = P2 j := fun j => by
    simp only [V]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show n + (g + 1) + 1 + j - n - g - 2 = j by omega]
  have m0 : ∀ t, t ≤ n → μ t = μ0 t := fun t h => by simp only [μ, ite_eq_left h]
  have m1 : ∀ t, n ≤ t → μ (t + 1) = μ t - 1 := fun t h => by
    by_cases e : t = n
    · subst e; simp only [μ]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · simp only [μ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  refine ⟨V, μ, v0 0 (by omega), m0 0 (by omega), ?_, ?_, ?_, ?_, v2⟩
  · show HT (V n) (μ n) (V (n + 1)) (μ (n + 1))
    rw [m1 n (Nat.le_refl _), v0 n (Nat.le_refl _), show V (n + 1) = P1 0 from v1 0 (by omega)]; exact a1 _
  · show HT (V (n + (g + 1))) (μ (n + (g + 1))) (V (n + (g + 1) + 1)) (μ (n + (g + 1) + 1))
    rw [m1 _ (by omega), show V (n + (g + 1) + 1) = P2 0 from v2 0, show n + (g + 1) = n + 1 + g by omega,
      v1 g (Nat.le_refl _)]; exact a2 _
  · intro t h1 h2 h3
    show TK (V t) (μ t) (V (t + 1)) (μ (t + 1))
    by_cases c1 : t < n
    · rw [v0 t (by omega), v0 (t + 1) (by omega), m0 t (by omega), m0 (t + 1) (by omega)]; exact h0 t c1
    rw [m1 t (by omega)]
    by_cases c2 : t < n + (g + 1)
    · obtain ⟨j, rfl⟩ : ∃ j, t = n + 1 + j := ⟨t - n - 1, by omega⟩
      rw [v1 j (by omega), show n + 1 + j + 1 = n + 1 + (j + 1) by omega, v1 (j + 1) (by omega)]
      exact f1 j (by omega) _
    · obtain ⟨j, rfl⟩ : ∃ j, t = n + (g + 1) + 1 + j := ⟨t - (n + (g + 1) + 1), by omega⟩
      rw [v2 j, show n + (g + 1) + 1 + j + 1 = n + (g + 1) + 1 + (j + 1) by omega, v2 (j + 1)]
      exact f2 j (by omega) _
  · rw [show n + (g + 1) = n + 1 + g by omega]; exact v1 g (Nat.le_refl _)

theorem Fr.const (U : Tape) : Fr (fun _ => U) 0 := fun t h => by omega

/-- What `sched` needs of the first hit. -/
def Ub : Fm → Nat → Prop
  | .one a, n => n + 1 ≤ 4 * 2 ^ a
  | .two _ k d, n => n + 1 ≤ 4 * (2 ^ k * 2 ^ d) ∧ 2 ≤ k

theorem Fr.dig (k : Nat) (U : Tape) : Fr (fun v => dig k v U) (2 ^ k - 1) := by
  have h := (Fr.const U).dn k
  rw [show 2 ^ k * (0 + 1) - 1 = 2 ^ k - 1 by omega] at h
  exact h

theorem dig_zero (k : Nat) (U : Tape) : dig k 0 U = x0n k U := Dn_lo (fun _ => U) k 0

theorem sched {f : Fm} {n m : Nat} {X : Tape} (h : Pa n m X f.word) (u : Ub f n) :
    ∃ V μ, V 0 = X ∧ μ 0 = m ∧ Bas V μ n (n + f.gap) f.A f.rt := by
  obtain ⟨V0, μ0, h1, h2, h3, h4⟩ := h.sched
  subst h1 h2
  cases f with
  | one a =>
    have p := Nat.two_pow_pos a
    have f1 := P4_fr.dn (a + 1)
    have a1 : ∀ m, HT (V0 n) m (Dn (a + 1) P4 0) (m - 1) := fun m => by
      have e := Dn_lo P4 (a + 1) 0
      rw [Nat.mul_zero] at e
      rw [h3, e]; exact HT.block false a m
    have a2 : ∀ m, HT (Dn (a + 1) P4 (2 ^ (a + 1) * (3 + 1) - 1)) m (dig (a + 3) 0 (Rb true)) (m - 1) := fun m => by
      have e := Dn_hi P4 (a + 1) 3
      rw [e, dig_zero, show x1n (a + 1) (P4 3) = bk false (a + 2) from (x1n_succ' (a + 1) blank).symm]
      exact HT.block false (a + 2) m
    obtain ⟨V, μ, b1, b2, b3, b4, b5, b6, b7⟩ := glue h4 a1 f1 a2 (Fr.dig (a + 3) (Rb true))
    have q : 2 ^ (a + 1) * (3 + 1) - 1 + 1 = 2 ^ (a + 3) := by simp only [Nat.pow_succ]; omega
    have q' := Nat.two_pow_pos (a + 3)
    rw [q] at b4 b5 b6 b7
    refine ⟨V, μ, b1, b2, ⟨?_, b3, b4, ?_, fun v _ => b7 v, ⟨false, a + 2, ?_, ?_, ?_, ?_⟩, ?_, by show 1 ≤ a + 1; omega⟩⟩
    · show n < n + 2 ^ (a + 3); omega
    · intro t c1; refine b5 t ?_
      have c2 : t < n + 2 ^ (a + 3) + 2 ^ (a + 3) := c1
      omega
    · show V (n + 2 ^ (a + 3)) = _
      rw [b6, Dn_hi P4 (a + 1) 3]; exact (x1n_succ' (a + 1) blank).symm
    · show a + 1 ≤ a + 2; omega
    · omega
    · have u' : n + 1 ≤ 4 * 2 ^ a := u
      show n + 2 ^ (a + 3) + 1 + 2 * 2 ^ (a + 1) ≤ 4 * 2 ^ (a + 2)
      simp only [Nat.pow_succ]; omega
    · have u' : n + 1 ≤ 4 * 2 ^ a := u
      show n + 2 ^ (a + 3) + 1 ≤ 6 * 2 ^ (a + 1)
      simp only [Nat.pow_succ]; omega
  | two b k d =>
    obtain ⟨u1, u2⟩ := u
    have p := Nat.two_pow_pos d
    have a1 : ∀ m, HT (V0 n) m (dig (d + 1) 0 (bk (!b) (k + 1 + b.toNat))) (m - 1) := fun m => by
      rw [h3, dig_zero]; exact HT.pair b k d m
    have e2 : dig (d + 1) (2 ^ (d + 1) - 1) (bk (!b) (k + 1 + b.toNat)) = bk (!b) (k + d + 2 + b.toNat) := by
      have e := Dn_hi (fun _ => bk (!b) (k + 1 + b.toNat)) (d + 1) 0
      rw [show 2 ^ (d + 1) * (0 + 1) - 1 = 2 ^ (d + 1) - 1 by omega] at e
      refine Eq.trans e ?_
      cases b
      · show x1n (d + 1) (i1 (i1 (x1n (k + 1) blank))) = i1 (i1 (x1n (k + d + 2) blank))
        rw [x1n_comm, x1n_comm, ← x1n_add, show d + 1 + (k + 1) = k + d + 2 by omega]
      · show x1n (d + 1) (x1n (k + 2) blank) = x1n (k + d + 3) blank
        rw [← x1n_add, show d + 1 + (k + 2) = k + d + 3 by omega]
    have a2 : ∀ m, HT (dig (d + 1) (2 ^ (d + 1) - 1) (bk (!b) (k + 1 + b.toNat))) m
        (dig (k + d + 2 + 2) 0 (Rb b)) (m - 1) := fun m => by
      rw [e2, dig_zero]
      have := HT.block (!b) (k + d + 2 + b.toNat) m
      cases b <;> exact this
    obtain ⟨V, μ, b1, b2, b3, b4, b5, b6, b7⟩ := glue h4 a1 (Fr.dig (d + 1) _) a2 (Fr.dig (k + d + 2 + 2) (Rb b))
    have p' := Nat.two_pow_pos (d + 1)
    have p2 := Nat.two_pow_pos (k + d + 2 + 2)
    rw [show 2 ^ (d + 1) - 1 + 1 = 2 ^ (d + 1) by omega] at b4 b5 b6 b7
    have q1 : 2 ^ (k + d + 2) = 4 * (2 ^ k * 2 ^ d) := by simp only [Nat.pow_succ, Nat.pow_add]; omega
    have q2 : 4 * 2 ^ d ≤ 2 ^ k * 2 ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) u2 : 2 ^ 2 ≤ 2 ^ k)
    have q3 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have q4 : 2 ^ (k + d + 2) ≤ 2 ^ (k + d + 2 + b.toNat) := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨V, μ, b1, b2, ⟨?_, b3, b4, ?_, fun v _ => b7 v, ⟨!b, k + d + 2 + b.toNat, ?_, ?_, ?_, ?_⟩, ?_, by show 1 ≤ k + d + 2; omega⟩⟩
    · show n < n + 2 ^ (d + 1); omega
    · intro t c1; refine b5 t ?_
      have c2 : t < n + 2 ^ (d + 1) + 2 ^ (k + d + 2 + 2) := c1
      omega
    · show V (n + 2 ^ (d + 1)) = _
      rw [b6]; exact e2
    · show k + d + 2 ≤ _; omega
    · omega
    · show n + 2 ^ (d + 1) + 1 + 2 * 2 ^ (k + d + 2) ≤ _
      omega
    · show n + 2 ^ (d + 1) + 1 ≤ 6 * 2 ^ (k + d + 2)
      omega

/-! ## Bounds of a run -/

/-- The g-frame of length `2 ^ (A + 2)` in which a one-block base has its second hit: a call. -/
def Call (t1 t2 A : Nat) (r : Bool) (T i : Nat) : Prop :=
  i = A + 2 ∧ r = true ∧ t1 < T ∧ T < t2 ∧ t2 ≤ T + 2 ^ (A + 1) ∧ 16 * (T + 2 ^ (A + 2)) ≤ 16 * t2 + 15 * 2 ^ (A + 2)

/-- The place of the second hit among the steps of a run. -/
def Rad (t1 t2 A : Nat) (r : Bool) (l s : Nat) : Prop :=
  ∀ T i, T + s ≤ 2 ^ i → 2 ^ i ≤ T + 2 ^ l → T ≤ t2 → i ≤ A ∨ (i = A + 1 ∧ T + 2 ^ i ≤ t2) ∨ Call t1 t2 A r T i

theorem Sp.bas {l s m : Nat} {X : Tape} (h : Sp l s m X) (hs : s ≤ 1) :
    ∃ V μ t1 t2 A r, V 0 = X ∧ μ 0 = m ∧ Bas V μ t1 t2 A r ∧ l + 2 ≤ A ∧ Rad t1 t2 A r l s := by
  obtain ⟨f, n, h1, h2⟩ := h
  have pl := Nat.two_pow_pos l
  cases f with
  | one a =>
    obtain ⟨a1, a2, a3⟩ := h2
    obtain ⟨V, μ, b1, b2, B⟩ := sched h1 (show n + 1 ≤ 4 * 2 ^ a by omega)
    refine ⟨V, μ, _, _, _, _, b1, b2, B, by show l + 2 ≤ a + 1; omega, fun T i c1 c2 c3 => ?_⟩
    have c4 : T ≤ n + 2 ^ (a + 3) := c3
    show i ≤ a + 1 ∨ (i = a + 1 + 1 ∧ T + 2 ^ i ≤ n + 2 ^ (a + 3)) ∨ Call n (n + 2 ^ (a + 3)) (a + 1) true T i
    have q : 2 ^ (l + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) a1
    simp only [Nat.pow_succ] at q c4 ⊢
    by_cases e1 : i ≤ a + 1
    · exact Or.inl e1
    by_cases e2 : i = a + 1 + 1
    · subst e2
      simp only [Nat.pow_succ] at c1 c2 ⊢
      exact Or.inr (Or.inl ⟨by trivial, by omega⟩)
    by_cases e3 : i = a + 1 + 2
    · subst e3
      simp only [Nat.pow_succ] at c1 c2
      refine Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩) <;> (try simp only [Nat.pow_succ]) <;> omega
    · have q2 : 2 ^ (a + 4) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Nat.pow_succ] at q2
      omega
  | two b k d =>
    obtain ⟨a1, a2, a3⟩ := h2
    obtain ⟨V, μ, b1, b2, B⟩ := sched h1 (show n + 1 ≤ 4 * (2 ^ k * 2 ^ d) ∧ 2 ≤ k from ⟨by omega, a3⟩)
    refine ⟨V, μ, _, _, _, _, b1, b2, B, by show l + 2 ≤ k + d + 2; omega, fun T i c1 c2 c3 => Or.inl ?_⟩
    have c4 : T ≤ n + 2 ^ (d + 1) := c3
    show i ≤ k + d + 2
    have p := Nat.two_pow_pos d
    have q2 : 4 * 2 ^ d ≤ 2 ^ k * 2 ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) a3 : 2 ^ 2 ≤ 2 ^ k)
    rw [Nat.pow_succ] at c4
    apply Nat.le_of_not_lt
    intro c
    have q3 : 2 ^ (k + d + 3) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) c
    have q1 : 2 ^ (k + d + 3) = 8 * (2 ^ k * 2 ^ d) := by simp only [Nat.pow_succ, Nat.pow_add]; omega
    omega

end H133770
