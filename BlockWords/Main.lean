import BlockWords.Class

/-!
# 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA (bbchallenge 133770) does not halt from blank tape

After 527 steps the machine is at `X0 W0` in front of the root context `1010 000..`, which is a step for ever (`run`);
`W0` is a class word with one more digit 1.
-/

namespace H133770

open TM

/-- Every number of steps can be made. -/
theorem al_gd : Gd fun m κ => ∀ R, Al m (κ R) :=
  ⟨fun {m m'} _ _ g h R => g.2 R m (Nat.le_refl _) ((h R).mono (by have := g.1; omega)), fun _ _ => Al.zero _⟩

/-- The word of the real run at step 527. -/
abbrev W0 : Tape := x1n 1 (S (dig 4 1 (Rb false)))

theorem run_root (m : Nat) : Al m (Bst (X0 W0) Rt) := by
  have h : Sp 5 0 m W0 := (cl m false 4 1 (by unfold good; decide)).sp.x1n 1
  exact run al_gd (fun _ _ => Rt) (fun _ p _ => r_root p) (fun _ _ => rfl) 0 0 m (fun m' _ => cl m') m (Nat.le_refl _)
    5 0 W0 [] m (by omega) h (by simp) (Or.inl (Nat.le_refl _)) (by omega) (by omega) blank

/-- 527 steps from blank tape. -/
theorem start : Stp 527 init = some (Bst (X0 W0) Rt) := by
  have h : lrun trans 527 ⟨[], [], .A⟩ = some
      ⟨[true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false,
      true, false, true, false, true, false, true, false, true, false, true],
      [true, false, true, false], .B⟩ := by decide +kernel
  refine (lrun_steps trans h).trans (congrArg some ?_)
  refine congr (congr (congrArg Cfg.mk ?_) ?_) rfl
  · rfl
  · rfl

/-- The machine makes any number of steps from blank tape. -/
theorem always (n : Nat) : Al n init := Al.back start (run_root _)

/-- The machine 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA does not halt from blank tape. -/
theorem not_halts : ¬ TM.Halts trans init := not_halts_of_forall trans always

/-! ## The same table started in state B -/

/-- (4) becomes (1, 1, 1) and then the overflow word (5). -/
theorem sp_four (m : Nat) : Sp 0 0 m (i1 (i1 (i1 blank))) :=
  ⟨.one 1, 2, ⟨_, _, P4_fr 1 (by omega) _, _, _, P4_fr 2 (by omega) _, rfl⟩, by omega, by decide, by decide⟩

theorem run_root_B (m : Nat) : Al m (Bst (X0 (i1 (i1 (i1 blank)))) Rt) :=
  run al_gd (fun _ _ => Rt) (fun _ p _ => r_root p) (fun _ _ => rfl) 0 0 m (fun m' _ => cl m') m (Nat.le_refl _)
    0 0 _ [] m (by omega) (sp_four m) (by simp) (Or.inl (Nat.le_refl _)) (by omega) (by omega) blank

/-- 62 steps from blank tape in state B. -/
theorem start_B : Stp 62 (blankCfg .B) = some (Bst (X0 (i1 (i1 (i1 blank)))) Rt) := by
  have h : lrun trans 62 ⟨[], [], .B⟩ = some
      ⟨[true, false, true, false, true, true, true, true], [true, false, true, false], .B⟩ := by decide +kernel
  exact lrun_steps trans h

theorem always_B (n : Nat) : Al n (blankCfg .B) := Al.back start_B (run_root_B _)

/-- The machine does not halt from blank tape in state B either. -/
theorem not_halts_B : ¬ TM.Halts trans (blankCfg .B) := not_halts_of_forall trans always_B

end H133770
