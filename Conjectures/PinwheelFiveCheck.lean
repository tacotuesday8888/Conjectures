module

public import Conjectures.PinwheelFiveData
public import Conjectures.PinwheelFiveObstruction

/-! Assemble independently kernel-checked blocks of a finite transition table. -/

@[expose] public section

namespace Conjectures.Pinwheel.FiveObstruction

/-- Evaluate a consecutive, bounded run of row checks. -/
def checkBlock (check : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkBlock check start n && check (start + n)

/-- The interval form lets two adjacent certificates compose without any new evaluation. -/
def RowsChecked (check : ℕ → Bool) (start len : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start + len → check i = true

theorem checkBlock_sound {check : ℕ → Bool} {start len : ℕ}
    (h : checkBlock check start len = true) : RowsChecked check start len := by
  induction len with
  | zero => intro i hl hu; omega
  | succ n ih =>
    obtain ⟨before, here⟩ := Bool.and_eq_true_iff.mp h
    intro i hl hu
    by_cases last : i = start + n
    · simpa only [last] using here
    · exact ih before i hl (by omega)

theorem rowsChecked_append {check : ℕ → Bool} {start left right : ℕ}
    (h₁ : RowsChecked check start left)
    (h₂ : RowsChecked check (start + left) right) :
    RowsChecked check start (left + right) := by
  intro i hl hu
  by_cases h : i < start + left
  · exact h₁ i hl h
  · exact h₂ i (by omega) (by omega)

theorem rowsChecked_from_zero {check : ℕ → Bool} {len : ℕ}
    (h : RowsChecked check 0 len) : ∀ i < len, check i = true := by
  intro i hi
  exact h i (Nat.zero_le _) (by omega)

/-! Each leaf checks a fixed interval of the external table. A proof combines its
children using interval arithmetic, so adjacent checks can run independently. -/

private noncomputable abbrev row : ℕ → Bool := rowOK stateAt destAt

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem block0 : RowsChecked row 0 1024 :=
  checkBlock_sound (by decide +kernel)
private theorem block1 : RowsChecked row 1024 1024 :=
  checkBlock_sound (by decide +kernel)
private theorem block2 : RowsChecked row 2048 1024 :=
  checkBlock_sound (by decide +kernel)
private theorem block3 : RowsChecked row 3072 1024 :=
  checkBlock_sound (by decide +kernel)
private theorem block4 : RowsChecked row 4096 1024 :=
  checkBlock_sound (by decide +kernel)
private theorem block5 : RowsChecked row 5120 1024 :=
  checkBlock_sound (by decide +kernel)
private theorem block6 : RowsChecked row 6144 1024 :=
  checkBlock_sound (by decide +kernel)
private theorem block7 : RowsChecked row 7168 254 :=
  checkBlock_sound (by decide +kernel)

/-- Every admissible choice reaches a smaller row with componentwise no greater ages. -/
theorem verified : ∀ i < tableSize, rowOK stateAt destAt i = true :=
  rowsChecked_from_zero
    (rowsChecked_append
      (rowsChecked_append (rowsChecked_append block0 block1) (rowsChecked_append block2 block3))
      (rowsChecked_append (rowsChecked_append block4 block5) (rowsChecked_append block6 block7)))

/-- The sorted nine-task instance with exact minimum five has no schedule. -/
theorem unschedulable : ¬Schedulable periods :=
  unschedulable_of_table stateAt destAt tableSize 7421
    (by decide +kernel) (by decide +kernel) verified

#print axioms verified
#print axioms unschedulable

end Conjectures.Pinwheel.FiveObstruction
