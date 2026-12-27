import BlockWords.Main

/-!
# The result for a plain definition of the machine

Nothing here depends on the definitions of the proof: a tape is a function on the integers, the program is read from the
standard text, a run is an iterated step, and halting means that the program has no entry for the current state and symbol.
-/

namespace Plain

/-- A configuration: the cells (true is the symbol 1), the place of the head, the state (0 is A). -/
structure Conf where
  tape : Int → Bool
  pos : Int
  state : Nat

section
/- `text` is a machine in the standard format: for each state the entries for the symbols 0 and 1. -/
variable (text : String)

/-- The entry for a state and a symbol: symbol to write, move, next state.  `none`: the machine halts. -/
def entry (q : Nat) (b : Bool) : Option (Bool × Int × Nat) :=
  match text.toList.drop (7 * q + if b then 3 else 0) with
  | w :: d :: s :: _ =>
    if w = '-' then none else some (w = '1', if d = 'R' then 1 else -1, s.toNat - 'A'.toNat)
  | _ => none

/-- One step; `none` if there is no entry. -/
def next (c : Conf) : Option Conf :=
  match entry text c.state (c.tape c.pos) with
  | none => none
  | some (w, d, q) => some ⟨fun i => if i = c.pos then w else c.tape i, c.pos + d, q⟩

/-- The configuration after `n` steps, `none` if the machine has halted before. -/
def run : Nat → Conf → Option Conf
  | 0, c => some c
  | n + 1, c => (run n c).bind (next text)

/-- Blank tape, state A. -/
def start : Conf := ⟨fun _ => false, 0, 0⟩

/-- The machine halts from blank tape: at some time it is in a configuration without an entry. -/
def Halts : Prop := ∃ n c, run text n start = some c ∧ entry text c.state (c.tape c.pos) = none

end

/-- A control: the two-state busy beaver halts by this definition (after 5 steps no entry is left). -/
example : Halts "1RB1LB_1LA---" := ⟨5, _, rfl, by decide⟩

/-! ## The connection with the proof -/

open TM H133770

/-- `num` numbers the states of the proof as in `text`. -/
def Same (text : String) (num : St → Nat) : Prop :=
  ∀ q b, entry text (num q) b =
    (H133770.trans q b).map fun x => (x.1, (match x.2.1 with | .R => 1 | .L => -1), num x.2.2)

section
variable {text : String} {num : St → Nat}

def Rel (num : St → Nat) (c : Conf) (d : Cfg St) : Prop :=
  c.state = num d.st ∧ (∀ n : Nat, d.l n = c.tape (c.pos - 1 - n)) ∧ ∀ n : Nat, d.r n = c.tape (c.pos + n)

theorem next_rel (sm : Same text num) {c : Conf} {d d' : Cfg St} (h : Rel num c d) (e : TM.step H133770.trans d = some d') :
    ∃ c', next text c = some c' ∧ Rel num c' d' := by
  obtain ⟨h1, h2, h3⟩ := h
  have h0 : d.r 0 = c.tape c.pos := by have := h3 0; simpa using this
  unfold TM.step at e
  unfold next
  rw [h1, ← h0, sm]
  cases ht : H133770.trans d.st (d.r 0) with
  | none => rw [ht] at e; cases e
  | some x =>
    obtain ⟨w, m, q⟩ := x
    rw [ht] at e
    cases m with
    | R =>
      simp only [Option.some.injEq] at e
      subst e
      refine ⟨_, rfl, rfl, fun n => ?_, fun n => ?_⟩
      · cases n with
        | zero => simp
        | succ n =>
          simp only [cons_succ, h2]
          rw [ite_eq_right (by omega)]; congr 1; omega
      · simp only [tail, h3]
        rw [ite_eq_right (by omega)]; congr 1; omega
    | L =>
      simp only [Option.some.injEq] at e
      subst e
      refine ⟨_, rfl, rfl, fun n => ?_, fun n => ?_⟩
      · simp only [tail, h2]
        rw [ite_eq_right (by omega)]; congr 1; omega
      · cases n with
        | zero =>
          simp only [cons_zero, h2]
          rw [ite_eq_right (by omega)]; congr 1
        | succ n =>
          cases n with
          | zero => simp only [cons_succ, cons_zero]; rw [ite_eq_left (by omega)]
          | succ n =>
            simp only [cons_succ, tail, h3]
            rw [ite_eq_right (by omega)]; congr 1; omega

theorem steps_last {n : Nat} {c d : Cfg St} (h : TM.steps H133770.trans (n + 1) c = some d) :
    ∃ e, TM.steps H133770.trans n c = some e ∧ TM.step H133770.trans e = some d := by
  obtain ⟨e, he⟩ := steps_le H133770.trans h
  cases hs : TM.step H133770.trans e with
  | none => have := steps_halt H133770.trans he hs 0; rw [this] at h; cases h
  | some d' =>
    have h2 : TM.steps H133770.trans 1 e = some d' := by simp [TM.steps, hs]
    rw [steps_seq H133770.trans he h2] at h
    exact ⟨e, he, h ▸ hs⟩

theorem run_rel (sm : Same text num) {q0 : St} (h0 : num q0 = 0) (n : Nat) :
    ∀ d, TM.steps H133770.trans n (blankCfg q0) = some d → ∃ c, run text n start = some c ∧ Rel num c d := by
  induction n with
  | zero =>
    intro d h
    cases h
    exact ⟨start, rfl, h0.symm, fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    intro d h
    obtain ⟨e, h1, h2⟩ := steps_last h
    obtain ⟨c, h3, h4⟩ := ih e h1
    obtain ⟨c', h5, h6⟩ := next_rel sm h4 h2
    exact ⟨c', by simp [run, h3, h5], h6⟩

theorem never (sm : Same text num) {q0 : St} (h0 : num q0 = 0) (h : ∀ n, Al n (blankCfg q0)) : ¬ Halts text := by
  rintro ⟨n, c, h1, h2⟩
  obtain ⟨d, hd⟩ := h (n + 1)
  obtain ⟨c', h3, _⟩ := run_rel sm h0 (n + 1) d hd
  simp [run, h1, next, h2] at h3

end

/-- 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA (bbchallenge 133770) does not halt from blank tape. -/
theorem never_halts : ¬ Halts "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA" :=
  never (num := fun | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5)
    (by intro q b; cases q <;> cases b <;> decide) rfl always

/-- 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB, the same table started in state B, does not halt from blank tape. -/
theorem never_halts_relative : ¬ Halts "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB" :=
  never (num := fun | .B => 0 | .C => 1 | .D => 2 | .E => 3 | .F => 4 | .A => 5)
    (by intro q b; cases q <;> cases b <;> decide) rfl always_B

end Plain
