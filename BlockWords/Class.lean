import BlockWords.Sched

/-!
# Runs of frames and the class words

`frm`: one frame over a base with known hits.  `run`: a base in front of groups and steps (RUN of `PROOF.md`), generic in
what is behind them.  `xm`: the ticks of a frame word (XM).  `cl`: the first hit of every class word ((Sp)).
-/

namespace H133770

open TM

/-- The frame word `w` over the base of age `T` has index `i`; its mode is the number of hits so far. -/
inductive Sta (V : Nat → Tape) (t1 t2 : Nat) : Nat → Nat → Tape → Prop
  | f {i T : Nat} : T ≤ t1 → Sta V t1 t2 i T (Fb i (V T))
  | g {b T : Nat} : t1 < T → T ≤ t2 → Sta V t1 t2 (b + 1) T (Gb b (V T))
  | h {b T : Nat} : t2 < T → T ≤ t2 + 2 ^ b → Sta V t1 t2 (b + 2) T (Hb b (V T))

/-- The frame word `w` is entered at age `T`; without a hit it takes `2 ^ i` ticks
(mode h: `2 ^ (i - 1)`, and a new base is pushed). -/
inductive Frm (V : Nat → Tape) (t1 t2 A : Nat) : Nat → Nat → Tape → Prop
  | f {i T : Nat} : T ≤ t1 → Frm V t1 t2 A i T (Fb (i + 1) (V T))
  | g {i T : Nat} : t1 < T → T ≤ t2 → Frm V t1 t2 A i T (Gb i (V T))
  | h {b T : Nat} : t2 < T → T + 2 ^ b ≤ t2 + 2 ^ (A + 1) → Frm V t1 t2 A (b + 1) T (Hb b (V T))

theorem ple {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

theorem p2 (a : Nat) : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; omega

variable {V : Nat → Tape} {μ : Nat → Nat} {t1 t2 A : Nat} {r : Bool}

theorem Sta.frm {i T : Nat} {w : Tape} (h : Sta V t1 t2 (i + 1) T w) (h' : t2 < T → i ≤ A + 1) : Frm V t1 t2 A i T w := by
  cases h with
  | f a => exact .f a
  | g a b => exact .g a b
  | @h b _ a c =>
    have := ple (show b + 1 ≤ A + 1 from by have := h' a; omega)
    rw [p2 b] at this
    exact .h a (by omega)

/-- The word of the next frame, after a step; the same word after a pop. -/
theorem Sta.grow {i T : Nat} {w : Tape} (h : Sta V t1 t2 i T w) (h' : t2 < T → i ≤ A + 1) :
    ∃ p, w = S p ∧ Frm V t1 t2 A i T (S (X1 p)) := by
  cases h with
  | f a => exact ⟨_, rfl, .f a⟩
  | g a b => exact ⟨_, rfl, .g a b⟩
  | @h b _ a c =>
    have q := ple (show b + 1 ≤ A from by have := h' a; omega)
    have q1 := p2 b
    have q2 := p2 A
    exact ⟨_, rfl, .h (b := b + 1) a (by omega)⟩

theorem Sta.pop {i T : Nat} {p : Tape} (h : Sta V t1 t2 i T (S p)) : Sta V t1 t2 (i + 1) T (S (X1 p)) := by
  generalize e : S p = w at h
  have inj : ∀ q, S p = S q → p = q := fun q h => congrArg (fun x => tail (tail x)) h
  cases h with
  | f a => rw [inj _ e]; exact .f a
  | g a b => rw [inj _ e]; exact .g a b
  | @h b _ a c =>
    have q1 := p2 b
    rw [inj _ e]; exact .h (b := b + 1) a (by omega)

/-- The bound for the age of a new base. -/
def Hb2 (t2 A : Nat) (r : Bool) (I : Nat) : Prop :=
  I ≤ t2 + 2 ^ (A + 1) ∨ (r = true ∧ 16 * I ≤ 16 * t2 + 15 * 2 ^ (A + 2))

/-- One frame: it closes, or a new base is born, or the word is the overflow word. -/
theorem frm {i T : Nat} {w : Tape} (B : Bas V μ t1 t2 A r) (F : Frm V t1 t2 A i T w)
    (ad : T ≤ t2 → i ≤ A + 1 ∨ Call t1 t2 A r T i) :
    (T ≤ t2 ∧ (t2 < T + 2 ^ i → i ≤ A + 1) ∧ T + 2 ^ i ≤ t2 + 2 ^ (A + 2) ∧ ∃ w', Sta V t1 t2 (i + 1) (T + 2 ^ i) w' ∧
      Goes (μ T) (fun R => Ast w (i1 R)) (μ (T + 2 ^ i)) (fun R => Bst w' (i1 R))) ∨
    (∃ lo hi, t2 ≤ lo ∧ T ≤ lo ∧ Hb2 t2 A r hi ∧ Born V μ (μ T) (fun R => Ast w (i1 R)) (i + 1) lo hi) ∨
    (i = 0 ∧ T = t2 ∧ w = Gb 0 (V t2)) := by
  have pi := Nat.two_pow_pos i
  have pA := Nat.two_pow_pos A
  have qA := p2 A
  have qA' : 2 ^ (A + 2) = 2 * 2 ^ (A + 1) := p2 (A + 1)
  have lt := B.lt
  cases F with
  | f a =>
    have hi : i ≤ A + 1 := by
      rcases ad (by omega) with h | h
      · exact h
      · have := h.2.2.1; omega
    have qi := ple hi
    by_cases c1 : T + 2 ^ i ≤ t1
    · exact Or.inl ⟨by omega, by omega, by omega, _, .f c1,
        (frame_f i T _ rfl fun t x y => B.ok t (by omega) (by omega) (by omega)).comp i1⟩
    by_cases c2 : T + 2 ^ i ≤ t2
    · refine Or.inl ⟨by omega, by omega, by omega, _, .g (by omega) c2, ?_⟩
      by_cases c3 : T = t1
      · subst c3
        exact ((frame_f0 i T _ rfl ⟨B.h1, fun t x y z => B.ok t (by omega) z (by omega)⟩).comp i1).trans (c1_g _ _)
      · cases i with
        | zero => simp at c1; omega
        | succ b =>
          exact (frame_f1 b T _ t1 rfl (by omega) (by omega) ⟨B.h1, fun t x y z => B.ok t (by omega) z (by omega)⟩).comp i1
    cases i with
    | zero => simp at c1 c2; omega
    | succ b =>
      have qb := p2 b
      have pb := Nat.two_pow_pos b
      by_cases c3 : T = t1
      · subst c3
        rcases frame_f0h b T _ t2 rfl lt (by omega) B.h1 B.h2 (fun t x y z => B.ok t (by omega) (by omega) z) with
          ⟨_, g⟩ | ⟨c4, g⟩
        · exact Or.inr (Or.inl ⟨t2, T + 2 ^ (b + 1), by omega, by omega, Or.inl (by omega), b, [], _, rfl, by omega,
            Nat.le_refl _, Or.inr (g.comp i1)⟩)
        · exact Or.inl ⟨by omega, fun _ => hi, by omega, _, .h (by omega) (by omega), g⟩
      · rcases frame_f2 (b + 1) T _ t1 t2 rfl (by omega) lt (by omega) B.h1 B.h2
          (fun t x y z u => B.ok t (by omega) z u) with ⟨j, ej, c4, g⟩ | g
        · have ej' : b = j := by omega
          subst ej'
          exact Or.inl ⟨by omega, fun _ => hi, by omega, _, .h (by omega) (by omega), g⟩
        · exact Or.inr (Or.inl ⟨t2, _, by omega, by omega, Or.inl (by omega), g⟩)
  | g a a' =>
    have up : T + 2 ^ i ≤ t2 + 2 ^ (A + 2) := by
      rcases ad a' with h | h
      · have := ple h; omega
      · have := h.1; subst this; omega
    by_cases c2 : T + 2 ^ i ≤ t2
    · exact Or.inl ⟨a', by omega, up, _, .g (by omega) c2,
        ((frame_g i T _ rfl fun t x y => B.ok t (by omega) (by omega) (by omega)).comp i1).trans (c1_g _ _)⟩
    cases i with
    | zero => 
      have : T = t2 := by simp at c2; omega
      subst this; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    | succ b =>
      have qb := p2 b
      have pb := Nat.two_pow_pos b
      have hh : Hb2 t2 A r (T + 2 ^ (b + 1)) := by
        rcases ad a' with h | h
        · have := ple h; exact Or.inl (by omega)
        · obtain ⟨h1, h2, _, _, _, h3⟩ := h
          rw [h1]; exact Or.inr ⟨h2, h3⟩
      by_cases c3 : T = t2
      · subst c3
        have g := frame_g0 b T _ rfl ⟨B.h2, fun t x y z => B.ok t (by omega) (by omega) z⟩
        exact Or.inr (Or.inl ⟨T, T + 2 ^ (b + 1), Nat.le_refl _, Nat.le_refl _, hh, b, [], T + 2 ^ b, rfl, by omega,
          by omega, Or.inl (g.comp i1)⟩)
      by_cases c4 : t2 ≤ T + 2 ^ b
      · have g := frame_g1_call b T _ t2 rfl (by omega) c4 ⟨B.h2, fun t x y z => B.ok t (by omega) (by omega) z⟩
        exact Or.inr (Or.inl ⟨t2, T + 2 ^ (b + 1), Nat.le_refl _, a', hh, b, [], _, rfl, by omega, Nat.le_refl _,
          Or.inr (g.comp i1)⟩)
      · have hi : b + 1 ≤ A + 1 := by
          rcases ad a' with h | h
          · exact h
          · obtain ⟨h1, _, _, _, h3, _⟩ := h
            have : b = A + 1 := by omega
            subst this; omega
        have g := frame_g1_late b T _ t2 rfl (by omega) (by omega) ⟨B.h2, fun t x y z => B.ok t (by omega) (by omega) z⟩
        exact Or.inl ⟨a', fun _ => hi, up, _, .h (by omega) (by omega), g⟩
  | @h b _ a c =>
    have pb := Nat.two_pow_pos b
    have g := frame_h b T _ rfl fun t x y => B.ok t (by omega) (by omega) (by omega)
    exact Or.inr (Or.inl ⟨T, T + 2 ^ b, by omega, Nat.le_refl _, Or.inl c, b, [], _, rfl, by omega, Nat.le_refl _,
      Or.inl (g.comp i1)⟩)

/-! ## New bases -/

/-- The digits `v` that can stand behind the root `Rb r`. -/
def good (r : Bool) (k v : Nat) : Prop :=
  v < 2 ^ k ∧ (r = true → 4 ≤ k → 16 * v < 15 * 2 ^ k) ∧ (r = false → 0 < k → 2 * v < 2 ^ k)

/-- The claim (Sp) with fuel `m`. -/
def CL (m : Nat) : Prop := ∀ r k v, good r k v → Sp1 k 0 m (S (dig k v (Rb r)))

theorem i1_tail (R : Tape) (h : R 0 = true) : i1 (tail R) = R := by
  funext n; cases n with
  | zero => exact h.symm
  | succ n => rfl

theorem ctx_one (gs : List Bool) {R : Tape} (h : R 0 = true) : ctx gs R 0 = true := by
  cases gs with
  | nil => exact h
  | cons x gs => cases x <;> rfl

theorem birth {M T n lo hi : Nat} {κ : Cx} (B : Bas V μ t1 t2 A r) (C : ∀ m, m < M → CL m) (h0 : 0 < μ T)
    (hM : μ T ≤ M) (h1 : t2 ≤ lo) (h2 : T ≤ lo) (h3 : Hb2 t2 A r hi) (h : Born V μ (μ T) κ n lo hi) :
    ∃ l' s' W' gs m', s' ≤ 1 ∧ m' < μ T ∧ Sp l' s' m' W' ∧ gs.length + l' = A + n ∧ A + 2 ≤ l' ∧ gs.length + 2 ≤ n ∧
      Goes (μ T) κ m' (fun R => Bst (X0 W') (ctx gs (i1 R))) := by
  obtain ⟨e, gs, I, a1, a2, a3, a4⟩ := h
  have pA := Nat.two_pow_pos A
  have qA := p2 A
  have qA' : 2 ^ (A + 2) = 2 * 2 ^ (A + 1) := p2 (A + 1)
  have hI : I ≤ t2 + 2 ^ (A + 2) := by
    rcases h3 with h | h
    · omega
    · have := h.2; omega
  have hm := B.mu T (I - T - 1) (by omega)
  rw [show T + (I - T - 1) + 1 = I by omega] at hm
  obtain ⟨v, rfl⟩ : ∃ v, I = t2 + 1 + v := ⟨I - t2 - 1, by omega⟩
  have hv : good r (A + 2) v := by
    refine ⟨by omega, fun _ _ => ?_, fun hr _ => ?_⟩
    · rcases h3 with h | h
      · omega
      · have := h.2; omega
    · rcases h3 with h | h
      · omega
      · rw [hr] at h; exact absurd h.1 (by simp)
  have Q := C (μ (t2 + 1 + v)) (by omega) r (A + 2) v hv
  rw [← B.dg v (by omega)] at Q
  rcases a4 with g | g
  · exact ⟨A + 2 + e, 0, _, gs, _, by omega, by omega, Q.sp.x1n e, by omega, by omega, by omega, g⟩
  · obtain ⟨Q1, m1, q1, q2⟩ := Q
    refine ⟨A + 2 + e, 1, _, gs, m1, by omega, ?_, q2.x0n (by omega) e, by omega, by omega, by omega, ?_⟩
    · have := q1.1; omega
    · have g2 := (q1.dn (e + 1)).2.comp fun R => tail (ctx gs (i1 R))
      simp only [i1_tail _ (ctx_one gs (show i1 _ 0 = true from rfl))] at g2
      exact g.trans g2

/-! ## Runs -/

/-- A property of families of configurations that can be pulled back along `Goes`. -/
structure Gd (G : Nat → Cx → Prop) : Prop where
  back : ∀ {m m' : Nat} {κ κ' : Cx}, Goes m κ m' κ' → G m' κ' → G m κ
  zero : ∀ κ, G 0 κ

/-- What is needed at the end of a run. -/
def Ex (G : Nat → Cx → Prop) (ρ : Tape → Tape) (c q M : Nat) : Prop :=
  ∀ V μ t1 t2 A r l s i T w, Bas V μ t1 t2 A r → l + 2 ≤ A → s ≤ 1 → Sp l s (μ 0) (V 0) → (i = 0 → T = 0) →
    Sta V t1 t2 i T w → (t2 < T → i ≤ A + 1) → (T ≤ t2 → i ≤ A + 1 ∨ Call t1 t2 A r T i) → c ≤ l + i → q ≤ 2 ^ l →
    μ T ≤ M → G (μ T) (fun R => Bst w (ρ R))

theorem run {G : Nat → Cx → Prop} (gd : Gd G) (st : Nat → Tape → Tape)
    (hs : ∀ J p R, St1 (Bst (S p) (st (J + 1) R)) (Ast (S (X1 p)) (st J R))) (h1 : ∀ J R, st J R 0 = true) (c q M : Nat)
    (C : ∀ m, m < M → CL m) : ∀ m, m ≤ M → ∀ l s W gs J, s ≤ 1 → Sp l s m W → gs.length ≤ l →
      (m ≤ J ∨ Ex G (st 0) c q M) → c ≤ l + gs.length + J → q ≤ 2 ^ l →
      G m (fun R => Bst (X0 W) (ctx gs (st J R))) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro hM l s W gs J hs1 hW hgs hJ hc hq
  obtain ⟨V, μ, t1, t2, A, r, e1, e2, B, lA, rad⟩ := hW.bas hs1
  subst e1 e2
  have key : ∀ n gs J i T w, gs.length + J = n → Sta V t1 t2 i T w → (i = 0 → T = 0) → (t2 < T → i ≤ A + 1) →
      T + s ≤ 2 ^ i → 2 ^ i ≤ T + 2 ^ l → (gs = [] ∨ i + gs.length ≤ l) → μ T ≤ μ 0 → (μ T ≤ J ∨ Ex G (st 0) c q M) →
      c ≤ l + i + gs.length + J → G (μ T) (fun R => Bst w (ctx gs (st J R))) := by
    intro n
    induction n with
    | zero =>
      intro gs J i T w hn hS h0 hh b1 b2 b3 hm hJ hc
      have g0 : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have j0 : J = 0 := by omega
      subst g0 j0
      rcases hJ with hJ | hJ
      · have : μ T = 0 := by omega
        rw [this]; exact gd.zero _
      · refine hJ V μ t1 t2 A r l s i T w B lA hs1 hW h0 hS hh (fun h => ?_) (by simpa using hc) hq (by omega)
        rcases rad T i b1 b2 h with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr h
    | succ n ihn =>
      intro gs J i T w hn hS h0 hh b1 b2 b3 hm hJ hc
      by_cases hz : μ T = 0
      · rw [hz]; exact gd.zero _
      have pi := Nat.two_pow_pos i
      have qi := p2 i
      -- a step, with `gs' J'` behind it
      have step : ∀ gs' J', gs'.length + J' = n → (gs' = [] ∨ i + 1 + gs'.length ≤ l) → (μ T ≤ J' + 1 ∨ Ex G (st 0) c q M) →
          c ≤ l + i + 1 + gs'.length + J' →
          (∀ p R, St1 (Bst (S p) (ctx gs (st J R))) (Ast (S (X1 p)) (ctx gs' (st J' R)))) →
          G (μ T) (fun R => Bst w (ctx gs (st J R))) := by
        intro gs' J' hn' b3' hJ' hc' hst
        obtain ⟨p, rfl, F⟩ := hS.grow hh
        refine gd.back (Goes.eqv fun R => hst p R) ?_
        have e : ∀ R, i1 (tail (ctx gs' (st J' R))) = ctx gs' (st J' R) := fun R => i1_tail _ (ctx_one gs' (h1 J' R))
        have ad : T ≤ t2 → i ≤ A + 1 ∨ Call t1 t2 A r T i := fun h => by
          rcases rad T i b1 b2 h with h | h | h
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · exact Or.inr h
        rcases frm B F ad with ⟨c1, c2, c3, w', hS', g⟩ | ⟨lo, hi, c1, c2, c3, c4⟩ | ⟨c1, c2, _⟩
        · have g' := g.comp fun R => tail (ctx gs' (st J' R))
          simp only [e] at g'
          have hm' := B.mu T (2 ^ i - 1) (by omega)
          rw [show T + (2 ^ i - 1) + 1 = T + 2 ^ i by omega] at hm'
          refine gd.back g' (ihn gs' J' (i + 1) (T + 2 ^ i) w' hn' hS' (by omega) (fun h => ?_) (by omega) (by omega) b3'
            (by omega) (hJ'.imp (by omega) id) (by omega))
          have hi := c2 h
          rcases rad T i b1 b2 c1 with h' | h' | h'
          · omega
          · omega
          · have := h'.1; omega
        · obtain ⟨l', s', W', gs2, m', d1, d2, d3, d4, d5, d6, d7⟩ := birth B C (by omega) (by omega) c1 c2 c3 c4
          have g' := d7.comp fun R => tail (ctx gs' (st J' R))
          simp only [e, ← ctx_append] at g'
          have hi2 : i ≤ A + 2 := by
            by_cases h : T ≤ t2
            · rcases ad h with h | h
              · omega
              · have := h.1; omega
            · have := hh (by omega); omega
          have ql := ple (show l ≤ l' by omega)
          refine gd.back g' (ih m' (by omega) (by omega) l' s' W' (gs2 ++ gs') J' d1 d3 ?_ (hJ'.imp (by omega) id) ?_
            (by omega))
          · rw [List.length_append]
            rcases b3' with h | h
            · subst h; simp only [List.length_nil]; omega
            · omega
          · rw [List.length_append]; omega
        · have := h0 c1; have := B.lt; omega
      cases gs with
      | nil =>
        cases J with
        | zero => simp at hn
        | succ J => exact step [] J (by simpa using hn) (Or.inl rfl) hJ (by simp at hc ⊢; omega) (fun p R => hs J p R)
      | cons x gs =>
        have b3' : i + 1 + gs.length ≤ l := by
          rcases b3 with h | h
          · cases h
          · simp at h; omega
        cases x with
        | true =>
          exact step gs J (by simp at hn; omega) (Or.inr b3') (hJ.imp (by omega) id) (by simp at hc ⊢; omega)
            (fun p R => r_step p _)
        | false =>
          obtain ⟨p, rfl, _⟩ := hS.grow (A := A) hh
          have q := ple (show i + 1 ≤ l by omega)
          exact gd.back (Goes.eqv fun R => r_pop p (ctx gs (st J R)))
            (ihn gs J (i + 1) T _ (by simp at hn; omega) hS.pop (by omega) (fun _ => by omega) (by omega) (by omega)
              (Or.inr b3') hm hJ (by simp at hc; omega))
  have pl := Nat.two_pow_pos l
  exact key _ gs J 0 0 (X0 (V 0)) rfl (Sta.f (by omega)) (fun _ => rfl) (fun h => by omega) (by simpa using hs1)
    (by simp; omega) (Or.inr (by omega)) (Nat.le_refl _) hJ (by omega)

/-! ## The ticks of a frame word -/

/-- After some more machine steps the word has made a tick, and its first hit is known. -/
def Gx (lam s m : Nat) (κ : Cx) : Prop := ∃ X' m', Goes m κ m' (fun R => Bst X' (i1 R)) ∧ Sp lam (s + 1) m' X'

theorem Gx.gd (lam s : Nat) : Gd (Gx lam s) :=
  ⟨fun g ⟨X', m', h1, h2⟩ => ⟨X', m', g.trans h1, h2⟩, fun κ => ⟨κ blank |>.l, 0, Goes.zero _ _ rfl, Sp.zero _ _ _⟩⟩

/-- The bounds for the number `s` of ticks that are gone. -/
def Sb (t2 A i T s : Nat) : Prop := (i = 0 → s ≤ T + 2 ^ A) ∧ (1 ≤ i → 2 * s ≤ T + 2 ^ A ∧ 2 * s ≤ t2 + 2 + 2 ^ A)

/-- From the words that can tick to all words. -/
theorem xmsp {i T lam s : Nat} {w : Tape} (B : Bas V μ t1 t2 A r) (F : Frm V t1 t2 A i T w) (hl : lam ≤ A + i)
    (sb : Sb t2 A i T s) (h : ¬ (i = 0 ∧ T = t2) → Sp1 lam s (μ T) w) : Sp lam s (μ T) w := by
  by_cases c : i = 0 ∧ T = t2
  · obtain ⟨rfl, rfl⟩ := c
    obtain ⟨b, k, w1, w2, w3, w4⟩ := B.w2
    have s1 := sb.1 rfl
    have q := ple hl
    have lt := B.lt
    cases F with
    | f a => omega
    | g a a' =>
      refine ⟨.two b k 0, 0, congrArg (Gb 0) w1, by omega, ?_, w3⟩
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] at q ⊢
      omega
  · exact (h c).sp

theorem xm (M : Nat) (C : ∀ m, m < M → CL m) : ∀ q, q ≤ M → ∀ (V : Nat → Tape) (μ : Nat → Nat) (t1 t2 A : Nat) (r : Bool)
    (i T : Nat) (w : Tape) (lam s : Nat), Bas V μ t1 t2 A r → Frm V t1 t2 A i T w → μ T = q →
    (T ≤ t2 → i ≤ A + 1 ∨ Call t1 t2 A r T i) → lam ≤ A + i → Sb t2 A i T s → ¬ (i = 0 ∧ T = t2) →
    Sp1 lam s (μ T) w := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
  intro hM V μ t1 t2 A r i T w lam s B F hq ad hl sb hne
  by_cases hz : μ T = 0
  · rw [hz]; exact ⟨w, 0, ⟨by omega, Goes.zero _ _ rfl⟩, Sp.zero _ _ _⟩
  have pi := Nat.two_pow_pos i
  have pA := Nat.two_pow_pos A
  have qA := p2 A
  have qA' : 2 ^ (A + 2) = 2 * 2 ^ (A + 1) := p2 (A + 1)
  rcases frm B F ad with ⟨c1, c2, c3, w', hS', g⟩ | ⟨lo, hi, c1, c2, c3, c4⟩ | ⟨c1, c2, _⟩
  · have hm' := B.mu T (2 ^ i - 1) (by omega)
    rw [show T + (2 ^ i - 1) + 1 = T + 2 ^ i by omega] at hm'
    refine ⟨w', _, ⟨hm', g⟩, ?_⟩
    have F' : Frm V t1 t2 A i (T + 2 ^ i) w' := hS'.frm c2
    have sb' : Sb t2 A i (T + 2 ^ i) (s + 1) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := sb.1 h; omega
      · have := sb.2 h
        have := ple h
        simp only [Nat.pow_one] at this
        omega
    refine xmsp B F' hl sb' fun hn => ih _ (by omega) (by omega) V μ t1 t2 A r i _ w' lam (s + 1) B F' rfl (fun h => ?_) hl
      sb' hn
    rcases ad c1 with h' | h'
    · exact Or.inl h'
    · obtain ⟨e, _, _, _, h3, _⟩ := h'
      subst e; omega
  · obtain ⟨l', s', W', gs, m', d1, d2, d3, d4, d5, d6, d7⟩ := birth B C (by omega) (by omega) c1 c2 c3 c4
    have hs2 := sb.2 (by omega)
    have up := B.up
    have pos := ple B.pos
    have ql := ple d5
    have hi2 : i ≤ A + 2 := by
      by_cases h : T ≤ t2
      · rcases ad h with h | h
        · omega
        · have := h.1; omega
      · cases F with
        | f a => have := B.lt; omega
        | g a a' => omega
        | @h b _ a c =>
          have := (Nat.pow_le_pow_iff_right (show 1 < 2 by omega)).1 (show 2 ^ b ≤ 2 ^ (A + 1) by omega)
          omega
    have ex : Ex (Gx lam s) (fun R => i1 R) (lam + 1) (s + 1) m' := by
      intro V μ t1 t2 A r l s1 i T w B lA hs1 hW h0 hS hh ad hc hq2 hm
      have q4 := ple lA
      simp only [Nat.pow_succ] at q4
      have pl := Nat.two_pow_pos l
      cases i with
      | zero =>
        have := h0 rfl
        subst this
        cases hS with
        | f a => exact ⟨_, _, Goes.refl _ _, hW.x0_free hs1 (by omega) (by omega) hq2⟩
      | succ i =>
        have F : Frm V t1 t2 A i T w := hS.frm fun h => by have := hh h; omega
        have sb1 : Sb t2 A i T (s + 1) := ⟨by omega, by omega⟩
        refine ⟨w, _, Goes.refl _ _, xmsp B F (by omega) sb1 fun hn => ih _ (by omega) (by omega) V μ t1 t2 A r i T w lam
          (s + 1) B F rfl (fun h => Or.inl ?_) (by omega) sb1 hn⟩
        rcases ad h with h | h
        · omega
        · have := h.1; omega
    have := run (Gx.gd lam s) (fun J R => x1n J (i1 R)) (fun J p R => r_step p _) (fun J R => by cases J <;> rfl)
      (lam + 1) (s + 1) m' (fun m hm => C m (by omega)) m' (Nat.le_refl _) l' s' W' gs 0 d1 d3 (by omega) (Or.inr ex)
      (by omega) (by omega)
    obtain ⟨X', m2, g1, g2⟩ := this
    exact ⟨X', m2, ⟨by have := g1.1; omega, d7.trans g1⟩, g2⟩
  · exact absurd ⟨c1, c2⟩ hne

/-! ## Class words -/

/-- `good` for the word with `a` digits 1 behind `dig j w`. -/
def Gc (r : Bool) (j w a : Nat) : Prop :=
  (r = true → 4 ≤ j + a → 16 * (w * 2 ^ a + 2 ^ a) < 15 * (2 ^ j * 2 ^ a) + 16) ∧
  (r = false → 0 < j + a → 2 * (w * 2 ^ a + 2 ^ a) < 2 ^ j * 2 ^ a + 2)

theorem Gc.odd {r : Bool} {j w a : Nat} (h : Gc r (j + 1) (2 * w + 1) a) : Gc r j w (a + 1) := by
  have e1 : (2 * w + 1) * 2 ^ a + 2 ^ a = w * 2 ^ (a + 1) + 2 ^ (a + 1) := by
    rw [p2, Nat.add_mul, Nat.mul_left_comm, Nat.mul_assoc]; omega
  have e2 : 2 ^ (j + 1) * 2 ^ a = 2 ^ j * 2 ^ (a + 1) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  unfold Gc at h ⊢
  rw [e1, e2] at h
  exact ⟨fun h1 h2 => h.1 h1 (by omega), fun h1 h2 => h.2 h1 (by omega)⟩

theorem Gc.even {r : Bool} {j w a : Nat} (h : Gc r (j + 1) (2 * w) a) : Gc r j w 0 := by
  have pa := Nat.two_pow_pos a
  have e2 : 2 ^ (j + 1) * 2 ^ a = 2 * (2 ^ j * 2 ^ a) := by rw [p2, Nat.mul_assoc]
  unfold Gc at h ⊢
  rw [e2, Nat.mul_assoc] at h
  simp only [Nat.pow_zero, Nat.mul_one]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have := h.1 h1 (by omega)
    apply Nat.lt_of_not_le
    intro c
    have := Nat.mul_le_mul_right (2 ^ a) (show 15 * 2 ^ j ≤ 16 * w by omega)
    rw [Nat.mul_assoc, Nat.mul_assoc] at this
    omega
  · have := h.2 h1 (by omega)
    apply Nat.lt_of_not_le
    intro c
    have := Nat.mul_le_mul_right (2 ^ a) (show 2 ^ j ≤ 2 * w by omega)
    rw [Nat.mul_assoc] at this
    omega

/-- A frame word over a class word: the first tick is a run of `b` steps and a pop. -/
theorem cl_frame {m j b : Nat} {y : Tape} (C : ∀ m', m' < m → CL m') (hy : Sp1 j 0 m y) :
    Sp1 (j + b + 2) 0 m (Fb (b + 1) y) := by
  by_cases hz : m = 0
  · subst hz; exact ⟨y, 0, ⟨by omega, Goes.zero _ _ rfl⟩, Sp.zero _ _ _⟩
  obtain ⟨y', m1, h1, h2⟩ := hy
  have hm := h1.1
  have g := (enter_f (V := fun t => Nat.casesOn t y fun _ => y') (μ := fun t => Nat.casesOn t m fun _ => m1) (T := 0) b
    h1).comp i1
  have ex : Ex (Gx (j + b + 2) 0) (fun R => P0 (i1 R)) (j + b) 1 m1 := by
    intro V μ t1 t2 A r l s1 i T w B lA hs1 hW h0 hS hh ad hc hq2 hm
    obtain ⟨p, rfl, F⟩ := hS.grow hh
    have q4 := ple lA
    simp only [Nat.pow_succ] at q4
    have pl := Nat.two_pow_pos l
    have sb1 : Sb t2 A i T 1 := ⟨by omega, by omega⟩
    exact ⟨_, _, Goes.eqv fun R => r_pop p (i1 R), xmsp B F (by omega) sb1 fun hn =>
      xm m1 (fun m' h => C m' (by omega)) _ hm V μ t1 t2 A r i T _ _ 1 B F rfl ad (by omega) sb1 hn⟩
  have := run (Gx.gd (j + b + 2) 0) (fun J R => x1n J (P0 (i1 R))) (fun J p R => r_step p _)
    (fun J R => by cases J <;> rfl) (j + b) 1 m1 (fun m' h => C m' (by omega)) m1 (Nat.le_refl _) j 1 y' [] b
    (by omega) h2 (by simp) (Or.inr ex) (by simp) (Nat.two_pow_pos j)
  obtain ⟨X', m2, g1, g2⟩ := this
  exact ⟨X', m2, ⟨by have := g1.1; omega, Goes.trans g g1⟩, g2⟩

/-- The words with at most three digits, all 1, over the root (1, 1). -/
theorem cl_ones {m i : Nat} (C : ∀ m', m' < m → CL m') (hi : i ≤ 2) : Sp1 (i + 1) 0 m (Fb (i + 1) blank) := by
  obtain ⟨V, μ, e1, e2, B⟩ := sched (f := .one 0) (n := 0) (m := m) (X := blank) rfl (by show 0 + 1 ≤ 4 * 2 ^ 0; decide)
  have h := xm m C m (Nat.le_refl _) V μ 0 (0 + 2 ^ 3) 1 true i 0 (Fb (i + 1) (V 0)) (i + 1) 0 B (.f (Nat.le_refl _)) e2
    (fun _ => Or.inl (by omega)) (by omega) ⟨by omega, by omega⟩ (by omega)
  rw [e1, e2] at h; exact h

theorem cl_in {m : Nat} (C : ∀ m', m' < m → CL m') (r : Bool) : ∀ j w a, w < 2 ^ j → Gc r j w a →
    Sp1 (j + a) 0 m (S (x1n a (dig j w (Rb r)))) := by
  intro j
  induction j with
  | zero =>
    intro w a hw hg
    have : w = 0 := by simpa using hw
    subst this
    unfold Gc at hg
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.one_mul] at hg ⊢
    cases r with
    | true =>
      cases a with
      | zero => exact ⟨X1 blank, m - 1, TK.d0 _ _, .one 1, 0, rfl, by omega, by decide, by decide⟩
      | succ i =>
        refine cl_ones C (Nat.le_of_not_lt fun h => ?_)
        have h1 := hg.1 rfl (by omega)
        have h2 := ple (show 4 ≤ i + 1 by omega)
        omega
    | false =>
      cases a with
      | zero =>
        exact ⟨_, _, P4_fr 0 (by omega) m, .one 1, 2, ⟨_, _, P4_fr 1 (by omega) _, _, _, P4_fr 2 (by omega) _, rfl⟩,
          by omega, by decide, by decide⟩
      | succ i =>
        have h1 := hg.2 rfl (by omega)
        have h2 := ple (show 1 ≤ i + 1 by omega)
        omega
  | succ j ih =>
    intro w a hw hg
    rw [p2] at hw
    rcases Nat.mod_two_eq_zero_or_one w with e | e
    · obtain ⟨w', rfl⟩ : ∃ w', w = 2 * w' := ⟨w / 2, by omega⟩
      have hy := ih w' 0 (by omega) hg.even
      rw [dig_even]
      cases a with
      | zero => exact hy.x0
      | succ b =>
        have := cl_frame (b := b) C hy
        rw [show j + 1 + (b + 1) = j + 0 + b + 2 by omega]
        exact this
    · obtain ⟨w', rfl⟩ : ∃ w', w = 2 * w' + 1 := ⟨w / 2, by omega⟩
      have hy := ih w' (a + 1) (by omega) hg.odd
      rw [dig_odd, ← x1n_succ', show j + 1 + a = j + (a + 1) by omega]
      exact hy

/-- (Sp) for all class words and any fuel. -/
theorem cl (m : Nat) : CL m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro r k v ⟨h1, h2, h3⟩
  have := cl_in ih r k v 0 h1 (by
    unfold Gc
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact ⟨fun a b => by have := h2 a b; omega, fun a b => by have := h3 a b; omega⟩)
  exact this

end H133770
