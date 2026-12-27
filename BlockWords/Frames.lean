import BlockWords.Sem

/-!
# Frames of a base word with known hit times

`V t` is the base after `t` ticks and `μ t` the fuel that is left then.  A frame (V, 4b+1, 1) that is entered at age `T`
takes `2^(b-1)` ticks of the base; `frame_*` give its exit for no hit, one hit and two hits (F0, F1, G1, F2 of
`PROOF.md`).
-/

namespace H133770

open TM

/-- A tick of the word `V`, in front of a 1. -/
def TK (V : Tape) (m : Nat) (V' : Tape) (m' : Nat) : Prop :=
  m' ≤ m - 1 ∧ Goes m (fun R => Ast V (i1 R)) m' (fun R => Bst V' (i1 R))

/-- A hit: the overflow word `Z` in front of `1010 (10)^i 111`. -/
def HT (Z : Tape) (m : Nat) (W : Tape) (m' : Nat) : Prop :=
  m' ≤ m - 1 ∧ ∀ i, Goes m (fun R => Ast Z (K0 (pw true false i (i1 (i1 (i1 R)))))) m' (fun R => Bst W (K0 (pw true false i R)))

section
variable (V : Nat → Tape) (μ : Nat → Nat)

abbrev OK (t : Nat) : Prop := TK (V t) (μ t) (V (t + 1)) (μ (t + 1))
abbrev HI (t : Nat) : Prop := HT (V t) (μ t) (V (t + 1)) (μ (t + 1))

/-- The base ticks normally at the ages `T ≤ t < U`. -/
abbrev Nor (T U : Nat) : Prop := ∀ t, T ≤ t → t < U → OK V μ t
/-- The same, with one hit at age `h`. -/
abbrev One (T U h : Nat) : Prop := HI V μ h ∧ ∀ t, T ≤ t → t < U → t ≠ h → OK V μ t

variable {V μ}

theorem enter {T : Nat} {κ : Cx} (ρ : Tape → Tape) (h : OK V μ T) (hd : ∀ R, St1 (κ R) (Ast (V T) (K0 (ρ R)))) :
    Goes (μ T) κ (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (ρ R)) :=
  ((Goes.eqv hd).trans (h.2.comp fun R => i0 (i1 (i0 (ρ R))))).trans (Goes.eqv fun _ => r_tick _ _)

theorem enter_hit {T : Nat} {κ : Cx} (ρ : Tape → Tape) (h : HI V μ T)
    (hd : ∀ R, St1 (κ R) (Ast (V T) (K0 (i1 (i1 (i1 (ρ R))))))) :
    Goes (μ T) κ (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (ρ R)) :=
  ((Goes.eqv hd).trans ((h.2 0).comp ρ)).trans (Goes.eqv fun _ => r_tick _ _)

theorem enter_f {T : Nat} (b : Nat) (h : OK V μ T) :
    Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (x1n b (P0 R))) :=
  enter _ h fun _ => desc_f b _ _

theorem enter_f_hit {T : Nat} (b : Nat) (h : HI V μ T) :
    Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (x1n b (i0 R))) :=
  enter_hit _ h fun R => (desc_f b _ R).of_eq (by simp only [P0, x1n_comm])

theorem enter_g {T : Nat} (b : Nat) (h : OK V μ T) :
    Goes (μ T) (fun R => Ast (Gb b (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (x1n b (i0 R))) :=
  enter _ h fun _ => desc_g b _ _

theorem enter_g_hit {T : Nat} (b : Nat) (h : HI V μ T) :
    Goes (μ T) (fun R => Ast (Gb (b + 1) (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (x1n b (i1 (i0 R)))) :=
  enter_hit _ h fun R => (desc_g (b + 1) _ R).of_eq (by simp only [x1n, x1n_comm])

theorem enter_h {T : Nat} (b : Nat) (h : OK V μ T) :
    Goes (μ T) (fun R => Ast (Hb b (V T)) R) (μ (T + 1)) (fun R => Bst (X0 (V (T + 1))) (x1n b (i1 (i0 R)))) :=
  enter _ h fun _ => desc_h b _ _

/-- `i` steps without a hit. -/
theorem runf (i : Nat) : ∀ T U, U + 1 = T + 2 ^ i → Nor V μ T U →
    Goes (μ T) (fun R => Bst (X0 (V T)) (x1n i R)) (μ U) (fun R => Bst (Fb i (V U)) R) := by
  induction i with
  | zero =>
    intro T U hU _
    have : U = T := by simpa using hU
    subst this; exact Goes.refl _ _
  | succ i ih =>
    intro T U hU h
    have p := Nat.two_pow_pos i
    have q : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    obtain ⟨M, hM⟩ : ∃ M, M + 1 = T + 2 ^ i := ⟨T + 2 ^ i - 1, by omega⟩
    have h1 := (ih T M hM fun t a b => h t a (by omega)).comp X1
    simp only [← x1n_succ'] at h1
    have h2 := h1.trans (Goes.eqv fun R => r_step _ R)
    have h3 := h2.trans (enter_f i (h M (by omega) (by omega)))
    have h4 := h3.trans ((ih (M + 1) U (by omega) fun t a b => h t (by omega) b).comp P0)
    exact h4.trans (Goes.eqv fun R => r_pop _ R)

theorem frame_f (b T U : Nat) (hU : U = T + 2 ^ b) (h : Nor V μ T U) :
    Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) R) (μ U) (fun R => Bst (Fb (b + 1) (V U)) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_f b (h T (by omega) (by omega))
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h t (by omega) c).comp P0)
  exact h2.trans (Goes.eqv fun R => r_pop _ R)

theorem frame_g (b T U : Nat) (hU : U = T + 2 ^ b) (h : Nor V μ T U) :
    Goes (μ T) (fun R => Ast (Gb b (V T)) R) (μ U) (fun R => Cst (i1 (Fb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_g b (h T (by omega) (by omega))
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h t (by omega) c).comp i0)
  exact h2.trans (Goes.eqv fun R => r_b0 _ R)

theorem frame_h (b T U : Nat) (hU : U = T + 2 ^ b) (h : Nor V μ T U) :
    Goes (μ T) (fun R => Ast (Hb b (V T)) R) (μ U) (fun R => Bst (S (Fb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_h b (h T (by omega) (by omega))
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h t (by omega) c).comp fun R => i1 (i0 R))
  exact h2.trans (Goes.eqv fun R => r_b10 _ R)

/-- The first tick of an f-frame is a hit. -/
theorem frame_f0 (b T U : Nat) (hU : U = T + 2 ^ b) (h : One V μ T U T) :
    Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) R) (μ U) (fun R => Cst (i1 (Fb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_f_hit b h.1
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h.2 t (by omega) c (by omega)).comp i0)
  exact h2.trans (Goes.eqv fun R => r_b0 _ R)

/-- The first tick of a g-frame is a hit: a push. -/
theorem frame_g0 (b T U : Nat) (hU : U = T + 2 ^ b) (h : One V μ T U T) :
    Goes (μ T) (fun R => Ast (Gb (b + 1) (V T)) R) (μ U) (fun R => Bst (S (Fb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have h1 := enter_g_hit b h.1
  have h2 := h1.trans ((runf b (T + 1) U (by omega) fun t a c => h.2 t (by omega) c (by omega)).comp fun R => i1 (i0 R))
  exact h2.trans (Goes.eqv fun R => r_b10 _ R)

theorem c1_g (b : Nat) (W : Tape) {m : Nat} :
    Goes m (fun R => Cst (i1 (Fb b W)) (i1 R)) m (fun R => Bst (Gb b W) (i1 R)) := Goes.eqv fun R => r_c1 _ R

theorem c1_h (b : Nat) (W : Tape) {m : Nat} :
    Goes m (fun R => Cst (i1 (Gb b W)) (i1 R)) m (fun R => Bst (Hb b W) (i1 R)) := Goes.eqv fun R => r_c1 _ R

/-- `i + 1` steps with one hit, in front of a 1. -/
theorem runf1 (i : Nat) : ∀ T U h, U + 1 = T + 2 ^ (i + 1) → T ≤ h → h < U → One V μ T U h →
    Goes (μ T) (fun R => Bst (X0 (V T)) (x1n (i + 1) (i1 R))) (μ U) (fun R => Bst (Gb i (V U)) (i1 R)) := by
  induction i with
  | zero =>
    intro T U h hU h1 h2 H
    have e1 : h = T := by simp at hU; omega
    have e2 : U = T + 2 ^ 0 := by simp at hU ⊢; omega
    subst e1
    exact ((Goes.eqv fun R => r_step _ (i1 R)).trans ((frame_f0 0 h U e2 H).comp i1)).trans (c1_g 0 _)
  | succ i ih =>
    intro T U h hU h1 h2 H
    have p := Nat.two_pow_pos i
    have q : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    have q' : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
    obtain ⟨M, hM⟩ : ∃ M, M + 1 = T + 2 ^ (i + 1) := ⟨T + 2 ^ (i + 1) - 1, by omega⟩
    rcases Nat.lt_trichotomy h M with hm | hm | hm
    · have g1 := (ih T M h hM h1 hm ⟨H.1, fun t a b => H.2 t a (by omega)⟩).comp fun R => i1 (i1 (i1 (i1 R)))
      have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
      have g3 := g2.trans ((frame_g (i + 1) M U (by omega) fun t a b => H.2 t (by omega) b (by omega)).comp i1)
      have g4 := g3.trans (c1_g _ _)
      simp only [x1n_succ' (i + 1)]
      exact g4
    · subst hm
      have g1 := (runf (i + 1) T h hM fun t a b => H.2 t a (by omega) (by omega)).comp fun R => X1 (i1 R)
      have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
      have g3 := g2.trans ((frame_f0 (i + 1) h U (by omega) ⟨H.1, fun t a b => H.2 t (by omega) b⟩).comp i1)
      have g4 := g3.trans (c1_g _ _)
      simp only [x1n_succ' (i + 1)]
      exact g4
    · have g1 := (runf (i + 1) T M hM fun t a b => H.2 t a (by omega) (by omega)).comp fun R => X1 (i1 R)
      have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
      have g3 := g2.trans ((enter_f (i + 1) (H.2 M (by omega) (by omega) (by omega))).comp i1)
      have g4 := g3.trans ((ih (M + 1) U h (by omega) (by omega) h2 ⟨H.1, fun t a b => H.2 t (by omega) b⟩).comp
        fun R => i1 (i1 (i0 (i1 R))))
      have g5 := g4.trans (Goes.eqv fun R => r_pop _ (i1 R))
      simp only [x1n_succ' (i + 1)]
      exact g5

/-- An f-frame with one hit that is not its first tick. -/
theorem frame_f1 (b T U h : Nat) (hU : U = T + 2 ^ (b + 1)) (h1 : T < h) (h2 : h < U) (H : One V μ T U h) :
    Goes (μ T) (fun R => Ast (Fb (b + 2) (V T)) R) (μ U) (fun R => Bst (Gb (b + 1) (V U)) R) := by
  have g1 := enter_f (b + 1) (H.2 T (by omega) (by omega) (by omega))
  have g2 := g1.trans ((runf1 b (T + 1) U h (by omega) (by omega) h2 ⟨H.1, fun t a c => H.2 t (by omega) c⟩).comp
    fun R => i1 (i1 (i0 R)))
  exact g2.trans (Goes.eqv fun R => r_pop _ R)

/-- The rest of a g-frame after its first tick, with one hit in the first half: a call. -/
theorem grun_call (b T U h M : Nat) (hU : U + 1 = T + 2 ^ (b + 1)) (hM : M + 1 = T + 2 ^ b) (h1 : T ≤ h) (h2 : h ≤ M)
    (H : One V μ T U h) :
    Goes (μ T) (fun R => Bst (X0 (V T)) (x1n (b + 1) (i0 R))) (μ U) (fun R => Ast (x1n (b + 1) (S (V U))) R) := by
  have p := Nat.two_pow_pos b
  have q : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  have e : (fun R => Bst (X0 (V T)) (x1n (b + 1) (i0 R))) = (fun R => Bst (X0 (V T)) (x1n b (X1 (i0 R)))) := by
    funext R; rw [x1n_succ']
  rw [e]
  rcases Nat.lt_or_eq_of_le h2 with hm | hm
  · cases b with
    | zero => simp at hM; omega
    | succ b =>
      have g1 := (runf1 b T M h hM h1 hm ⟨H.1, fun t a c => H.2 t a (by omega)⟩).comp fun R => i1 (i1 (i1 (i0 R)))
      have g2 := g1.trans (Goes.eqv fun R => r_step _ (i0 R))
      have g3 := g2.trans ((frame_g (b + 1) M U (by omega) fun t a c => H.2 t (by omega) c (by omega)).comp i0)
      exact g3.trans (Goes.eqv fun R => r_c0 _ R)
  · subst hm
    have g1 := (runf b T h hM fun t a c => H.2 t a (by omega) (by omega)).comp fun R => X1 (i0 R)
    have g2 := g1.trans (Goes.eqv fun R => r_step _ (i0 R))
    have g3 := g2.trans ((frame_f0 b h U (by omega) ⟨H.1, fun t a c => H.2 t (by omega) c⟩).comp i0)
    exact g3.trans (Goes.eqv fun R => r_c0 _ R)

/-- The same with the hit in the second half: late. -/
theorem grun_late (b T U h M : Nat) (hU : U + 1 = T + 2 ^ (b + 1)) (hM : M + 1 = T + 2 ^ b) (h1 : M < h) (h2 : h < U)
    (H : One V μ T U h) :
    Goes (μ T) (fun R => Bst (X0 (V T)) (x1n (b + 1) (i0 R))) (μ U) (fun R => Cst (i1 (Gb b (V U))) R) := by
  have p := Nat.two_pow_pos b
  have q : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  have e : (fun R => Bst (X0 (V T)) (x1n (b + 1) (i0 R))) = (fun R => Bst (X0 (V T)) (x1n b (X1 (i0 R)))) := by
    funext R; rw [x1n_succ']
  rw [e]
  cases b with
  | zero => simp at hM hU; omega
  | succ b =>
    have g1 := (runf (b + 1) T M hM fun t a c => H.2 t a (by omega) (by omega)).comp fun R => X1 (i0 R)
    have g2 := g1.trans (Goes.eqv fun R => r_step _ (i0 R))
    have g3 := g2.trans ((frame_f1 b M U h (by omega) h1 h2 ⟨H.1, fun t a c => H.2 t (by omega) c⟩).comp i0)
    exact g3.trans (Goes.eqv fun R => r_b0 _ R)

theorem frame_g1_call (b T U h : Nat) (hU : U = T + 2 ^ (b + 1)) (h1 : T < h) (h2 : h ≤ T + 2 ^ b) (H : One V μ T U h) :
    Goes (μ T) (fun R => Ast (Gb (b + 1) (V T)) R) (μ U) (fun R => Ast (x1n (b + 1) (S (V U))) R) := by
  have p := Nat.two_pow_pos b
  have q : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  exact (enter_g (b + 1) (H.2 T (by omega) (by omega) (by omega))).trans
    (grun_call b (T + 1) U h (T + 2 ^ b) (by omega) (by omega) (by omega) h2 ⟨H.1, fun t a c => H.2 t (by omega) c⟩)

theorem frame_g1_late (b T U h : Nat) (hU : U = T + 2 ^ (b + 1)) (h1 : T + 2 ^ b < h) (h2 : h < U) (H : One V μ T U h) :
    Goes (μ T) (fun R => Ast (Gb (b + 1) (V T)) (i1 R)) (μ U) (fun R => Bst (Hb b (V U)) (i1 R)) := by
  have p := Nat.two_pow_pos b
  exact (((enter_g (b + 1) (H.2 T (by omega) (by omega) (by omega))).trans
    (grun_late b (T + 1) U h (T + 2 ^ b) (by omega) (by omega) (by omega) h2 ⟨H.1, fun t a c => H.2 t (by omega) c⟩)).comp
      i1).trans (c1_h _ _)

/-! ## Two hits -/

/-- A context: groups `1111` (true, a step) and `1110` (false, a pop) in front of `R`. -/
def ctx : List Bool → Tape → Tape
  | [], R => R
  | true :: gs, R => X1 (ctx gs R)
  | false :: gs, R => P0 (ctx gs R)

theorem ctx_append (a b : List Bool) (R : Tape) : ctx (a ++ b) R = ctx a (ctx b R) := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp only [List.cons_append, ctx, ih]

variable (V μ)

/-- A new base, made of the base of age `I`, with `e` digits, in front of the groups `gs` that are left of `n`: by a push,
or by a call that is still to be made. -/
def Born (m : Nat) (κ : Cx) (n lo hi : Nat) : Prop :=
  ∃ e gs I, e + 2 + gs.length = n ∧ lo < I ∧ I ≤ hi ∧
    (Goes m κ (μ I) (fun R => Bst (X0 (x1n e (S (V I)))) (ctx gs (i1 R))) ∨
     Goes m κ (μ I) (fun R => Ast (x1n (e + 1) (S (V I))) (ctx gs (i1 R))))

variable {V μ}

theorem Born.pre {m m' : Nat} {κ κ' : Cx} {n lo hi hi' : Nat} (g : Goes m κ m' κ') (h : Born V μ m' κ' n lo hi)
    (hh : hi ≤ hi') : Born V μ m κ n lo hi' := by
  obtain ⟨e, gs, I, h1, h2, h3, h4⟩ := h
  exact ⟨e, gs, I, h1, h2, by omega, h4.imp g.trans g.trans⟩

theorem Born.step {m : Nat} {κ κ' : Cx} {n lo hi : Nat} (x : Bool) (h : Born V μ m κ n lo hi)
    (e : ∀ R, κ' R = κ (ctx [x] (i1 R) |> TM.tail)) : Born V μ m κ' (n + 1) lo hi := by
  obtain ⟨k, gs, I, h1, h2, h3, h4⟩ := h
  have e' : κ' = fun R => κ (TM.tail (ctx [x] (i1 R))) := funext e
  have t1 : ∀ R, i1 (TM.tail (ctx [x] (i1 R))) = ctx [x] (i1 R) := by
    intro R; cases x <;> (funext j; cases j <;> rfl)
  refine ⟨k, gs ++ [x], I, by simp; omega, h2, h3, ?_⟩
  subst e'
  rcases h4 with g | g
  · refine Or.inl ?_
    have := g.comp fun R => TM.tail (ctx [x] (i1 R))
    simpa only [t1, ctx_append] using this
  · refine Or.inr ?_
    have := g.comp fun R => TM.tail (ctx [x] (i1 R))
    simpa only [t1, ctx_append] using this

/-- An f-frame that starts with a hit and has a second one: a call or late. -/
theorem frame_f0h (b T U h : Nat) (hU : U = T + 2 ^ (b + 1)) (h1 : T < h) (h2 : h < U) (H0 : HI V μ T) (H1 : HI V μ h)
    (H : ∀ t, T < t → t < U → t ≠ h → OK V μ t) :
    (h ≤ T + 2 ^ b ∧ Goes (μ T) (fun R => Ast (Fb (b + 2) (V T)) R) (μ U) (fun R => Ast (x1n (b + 1) (S (V U))) R)) ∨
    (T + 2 ^ b < h ∧
      Goes (μ T) (fun R => Ast (Fb (b + 2) (V T)) (i1 R)) (μ U) (fun R => Bst (Hb b (V U)) (i1 R))) := by
  have p := Nat.two_pow_pos b
  have q : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  have g1 := enter_f_hit (b + 1) H0
  by_cases hb : h ≤ T + 2 ^ b
  · exact Or.inl ⟨hb, g1.trans (grun_call b (T + 1) U h (T + 2 ^ b) (by omega) (by omega) (by omega) hb
      ⟨H1, fun t a c => H t (by omega) c⟩)⟩
  · exact Or.inr ⟨by omega, ((g1.trans (grun_late b (T + 1) U h (T + 2 ^ b) (by omega) (by omega) (by omega) h2
      ⟨H1, fun t a c => H t (by omega) c⟩)).comp i1).trans (c1_h _ _)⟩

/-- `i` steps with two hits. -/
theorem runf2 (i : Nat) : ∀ T U h1 h2, U + 1 = T + 2 ^ i → T ≤ h1 → h1 < h2 → h2 < U → HI V μ h1 → HI V μ h2 →
    (∀ t, T ≤ t → t < U → t ≠ h1 → t ≠ h2 → OK V μ t) →
    (∃ j, i = j + 2 ∧ T + 2 ^ (j + 1) ≤ h2 ∧
      Goes (μ T) (fun R => Bst (X0 (V T)) (x1n i (i1 R))) (μ U) (fun R => Bst (Hb j (V U)) (i1 R))) ∨
    Born V μ (μ T) (fun R => Bst (X0 (V T)) (x1n i (i1 R))) i h2 U := by
  induction i with
  | zero => intro T U h1 h2 hU a b c; simp at hU; omega
  | succ i ih =>
    intro T U h1 h2 hU a1 a2 a3 H1 H2 H
    have p := Nat.two_pow_pos i
    have q : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
    obtain ⟨M, hM⟩ : ∃ M, M + 1 = T + 2 ^ i := ⟨T + 2 ^ i - 1, by omega⟩
    have eq0 : (fun R => Bst (X0 (V T)) (x1n (i + 1) (i1 R))) = (fun R => Bst (X0 (V T)) (x1n i (X1 (i1 R)))) := by
      funext R; rw [x1n_succ']
    rw [eq0]
    by_cases c1 : h2 < M
    · -- both hits in the first steps
      rcases ih T M h1 h2 hM a1 a2 c1 H1 H2 (fun t a b => H t a (by omega)) with ⟨j, ej, _, g⟩ | g
      · subst ej
        have q2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
        have g1 := g.comp fun R => i1 (i1 (i1 (i1 R)))
        have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
        have g3 := g2.trans ((frame_h (j + 1) M (M + 2 ^ (j + 1)) rfl
          fun t a b => H t (by omega) (by omega) (by omega) (by omega)).comp i1)
        exact Or.inr ⟨j + 1, [], M + 2 ^ (j + 1), rfl, by omega, by omega, Or.inl g3⟩
      · exact Or.inr ((g.step true fun R => rfl).pre (Goes.refl _ _) (by omega))
    by_cases c2 : h1 < M
    · -- the second hit in the last step
      cases i with
      | zero => simp at hM; omega
      | succ i =>
        have q2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
        have p2 := Nat.two_pow_pos i
        have g1 := (runf1 i T M h1 hM a1 c2 ⟨H1, fun t a b c => H t a (by omega) c (by omega)⟩).comp
          fun R => i1 (i1 (i1 (i1 R)))
        have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
        by_cases c3 : h2 = M
        · subst c3
          have g3 := g2.trans ((frame_g0 i h2 (h2 + 2 ^ i) rfl
            ⟨H2, fun t a b c => H t (by omega) (by omega) (by omega) c⟩).comp i1)
          exact Or.inr ⟨i, [], h2 + 2 ^ i, rfl, by omega, by omega, Or.inl g3⟩
        · by_cases c4 : h2 ≤ M + 2 ^ i
          · have g3 := g2.trans ((frame_g1_call i M U h2 (by omega) (by omega) c4
              ⟨H2, fun t a b c => H t (by omega) (by omega) (by omega) c⟩).comp i1)
            exact Or.inr ⟨i, [], U, rfl, by omega, by omega, Or.inr g3⟩
          · have g3 := g2.trans (frame_g1_late i M U h2 (by omega) (by omega) (by omega)
              ⟨H2, fun t a b c => H t (by omega) (by omega) (by omega) c⟩)
            exact Or.inl ⟨i, rfl, by omega, g3⟩
    have g1 := (runf i T M hM fun t a b => H t a (by omega) (by omega) (by omega)).comp fun R => X1 (i1 R)
    have g2 := g1.trans (Goes.eqv fun R => r_step _ (i1 R))
    cases i with
    | zero => simp at hM hU; omega
    | succ i =>
      have q2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
      have p2 := Nat.two_pow_pos i
      by_cases c3 : h1 = M
      · -- the last step starts with the first hit
        subst c3
        rcases frame_f0h i h1 U h2 (by omega) a2 a3 H1 H2 (fun t a b c => H t (by omega) b (by omega) c) with ⟨_, g⟩ | ⟨_, g⟩
        · exact Or.inr ⟨i, [], U, rfl, by omega, by omega, Or.inr (g2.trans (g.comp i1))⟩
        · exact Or.inl ⟨i, rfl, by omega, g2.trans g⟩
      · -- both hits inside the last step
        have g3 := g2.trans ((enter_f (i + 1) (H M (by omega) (by omega) (by omega) (by omega))).comp i1)
        rcases ih (M + 1) U h1 h2 (by omega) (by omega) a2 a3 H1 H2 (fun t a b => H t (by omega) b) with ⟨j, ej, b1, g⟩ | g
        · have ej' : i = j + 1 := by omega
          subst ej'
          have q3 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
          have g4 := g3.trans (g.comp fun R => i1 (i1 (i0 (i1 R))))
          exact Or.inl ⟨j + 1, rfl, by omega, g4.trans (Goes.eqv fun R => r_pop _ (i1 R))⟩
        · exact Or.inr ((g.step false fun R => rfl).pre g3 (Nat.le_refl _))

/-- An f-frame with two hits, both after its first tick. -/
theorem frame_f2 (b T U h1 h2 : Nat) (hU : U = T + 2 ^ b) (a1 : T < h1) (a2 : h1 < h2) (a3 : h2 < U)
    (H1 : HI V μ h1) (H2 : HI V μ h2) (H : ∀ t, T ≤ t → t < U → t ≠ h1 → t ≠ h2 → OK V μ t) :
    (∃ j, b = j + 1 ∧ T + 2 ^ j ≤ h2 ∧
      Goes (μ T) (fun R => Ast (Fb (b + 1) (V T)) (i1 R)) (μ U) (fun R => Bst (Hb j (V U)) (i1 R))) ∨
    Born V μ (μ T) (fun R => Ast (Fb (b + 1) (V T)) (i1 R)) (b + 1) h2 U := by
  have g3 := (enter_f b (H T (by omega) (by omega) (by omega) (by omega))).comp i1
  rcases runf2 b (T + 1) U h1 h2 (by omega) (by omega) a2 a3 H1 H2 (fun t a b => H t (by omega) b) with ⟨j, ej, b1, g⟩ | g
  · subst ej
    have g4 := g3.trans (g.comp fun R => i1 (i1 (i0 (i1 R))))
    exact Or.inl ⟨j + 1, rfl, by omega, g4.trans (Goes.eqv fun R => r_pop _ (i1 R))⟩
  · exact Or.inr ((g.step false fun R => rfl).pre g3 (Nat.le_refl _))

end

end H133770
