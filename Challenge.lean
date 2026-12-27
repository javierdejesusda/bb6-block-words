/-!
# The statement

This is the only file to read to know what is proved; `Solution.lean` proves the two theorems at the end.  A tape is a
function on the integers, the program is read from the standard text, a run is an iterated step, and halting means that the
program has no entry for the current state and symbol.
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

/-- 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA (bbchallenge 133770) does not halt from blank tape. -/
theorem never_halts : ¬ Halts "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA" := by
  sorry

/-- 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB, the same table started in state B, does not halt from blank tape. -/
theorem never_halts_relative : ¬ Halts "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB" := by
  sorry

end Plain
