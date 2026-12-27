/-!
# The machine and its runs

A tape is split at the head into two streams of cells: `l` lists the cells left of the head, nearest first, and `r` the
cell under the head and the cells right of it.  A lemma for all `l` and `r` holds for every surrounding tape.  Runs from
blank tape are computed on finite lists (`lrun`) and carried over to streams (`lrun_steps`).
-/

namespace TM

/-- One side of the tape, nearest cell first. -/
abbrev Tape := Nat → Bool

/-- The cell `a` in front of `s`. -/
def cons (a : Bool) (s : Tape) : Tape
  | 0 => a
  | n + 1 => s n

/-- `s` without its first cell. -/
def tail (s : Tape) : Tape := fun n => s (n + 1)

/-- Only 0s. -/
def blank : Tape := fun _ => false

@[simp] theorem cons_zero (a : Bool) (s : Tape) : cons a s 0 = a := rfl
@[simp] theorem cons_succ (a : Bool) (s : Tape) (n : Nat) : cons a s (n + 1) = s n := rfl

inductive Dir where
  | L | R
  deriving DecidableEq

/-- A configuration: the tape left of the head, the tape from the head on, the state. -/
structure Cfg (Q : Type) where
  l : Tape
  r : Tape
  st : Q

section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- One step, `none` if the table has no entry. -/
def step (c : Cfg Q) : Option (Cfg Q) :=
  match δ c.st (c.r 0) with
  | none => none
  | some (w, .R, q) => some ⟨cons w c.l, tail c.r, q⟩
  | some (w, .L, q) => some ⟨tail c.l, cons (c.l 0) (cons w (tail c.r)), q⟩

/-- `n` steps, `none` if the machine halts before. -/
def steps : Nat → Cfg Q → Option (Cfg Q)
  | 0, c => some c
  | n + 1, c =>
    match step δ c with
    | none => none
    | some d => steps n d

/-- Blank tape, state `q`. -/
def blankCfg (q : Q) : Cfg Q := ⟨blank, blank, q⟩

theorem steps_add (a b : Nat) (c : Cfg Q) : steps δ (a + b) c = (steps δ a c).bind (steps δ b) := by
  induction a generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [steps]
    cases step δ c with
    | none => rfl
    | some d => exact ih d

theorem steps_seq {a b : Nat} {c d e : Cfg Q} (h : steps δ a c = some d) (h' : steps δ b d = some e) :
    steps δ (a + b) c = some e := by
  rw [steps_add, h]; exact h'

theorem steps_le {a b : Nat} {c e : Cfg Q} (h : steps δ (a + b) c = some e) : ∃ d, steps δ a c = some d := by
  rw [steps_add] at h
  cases ha : steps δ a c with
  | none => rw [ha] at h; cases h
  | some d => exact ⟨d, rfl⟩

theorem steps_halt {a : Nat} {c d : Cfg Q} (h : steps δ a c = some d) (hd : step δ d = none) (b : Nat) :
    steps δ (a + (b + 1)) c = none := by
  rw [steps_add, h]
  simp [steps, hd]

/-- The machine halts from `c`. -/
def Halts (c : Cfg Q) : Prop := ∃ n d, steps δ n c = some d ∧ step δ d = none

theorem not_halts_of_forall {c : Cfg Q} (h : ∀ n, ∃ d, steps δ n c = some d) : ¬ Halts δ c := by
  rintro ⟨n, d, h1, h2⟩
  obtain ⟨e, he⟩ := h (n + 1)
  rw [steps_halt δ h1 h2 0] at he
  cases he

/-! ## Runs on lists -/

/-- The cells of a list, then only 0s. -/
def ofList (w : List Bool) : Tape := w.foldr cons blank

theorem ofList_head (w : List Bool) : ofList w 0 = w.headD false := by cases w <;> rfl
theorem ofList_tail (w : List Bool) : tail (ofList w) = ofList w.tail := by cases w <;> rfl

/-- A configuration with finitely many cells written. -/
structure LCfg (Q : Type) where
  l : List Bool
  r : List Bool
  st : Q
  deriving DecidableEq

def LCfg.cfg (c : LCfg Q) : Cfg Q := ⟨ofList c.l, ofList c.r, c.st⟩

def lstep (c : LCfg Q) : Option (LCfg Q) :=
  match δ c.st (c.r.headD false) with
  | none => none
  | some (w, .R, q) => some ⟨w :: c.l, c.r.tail, q⟩
  | some (w, .L, q) => some ⟨c.l.tail, c.l.headD false :: w :: c.r.tail, q⟩

def lrun : Nat → LCfg Q → Option (LCfg Q)
  | 0, c => some c
  | n + 1, c =>
    match lstep δ c with
    | none => none
    | some d => lrun n d

theorem lstep_step {c d : LCfg Q} (h : lstep δ c = some d) : step δ c.cfg = some d.cfg := by
  unfold lstep at h
  unfold step LCfg.cfg
  simp only [ofList_head, ofList_tail]
  split at h
  · cases h
  · cases h; rfl
  · cases h; rfl

theorem lrun_steps {n : Nat} {c d : LCfg Q} (h : lrun δ n c = some d) : steps δ n c.cfg = some d.cfg := by
  induction n generalizing c with
  | zero => cases h; rfl
  | succ n ih =>
    simp only [lrun] at h
    cases e : lstep δ c with
    | none => rw [e] at h; cases h
    | some c' =>
      rw [e] at h
      simp only [steps, lstep_step δ e]
      exact ih h

end

end TM

namespace H133770

open TM

inductive St where
  | A | B | C | D | E | F
  deriving DecidableEq

/-- The table of 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: symbol to write, move, next state; `none` halts. -/
def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true  => some (false, .L, .C)
  | .B, false => some (true, .R, .C)
  | .B, true  => some (false, .R, .A)
  | .C, false => some (true, .L, .D)
  | .C, true  => some (true, .L, .A)
  | .D, false => some (true, .R, .E)
  | .D, true  => some (true, .L, .D)
  | .E, false => none
  | .E, true  => some (true, .R, .F)
  | .F, false => some (false, .R, .D)
  | .F, true  => some (true, .R, .A)

/-- Blank tape, state A. -/
abbrev init : Cfg St := blankCfg .A

end H133770
