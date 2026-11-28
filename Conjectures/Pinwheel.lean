import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer pinwheel scheduling with minimum period five (Kawamura 2025, Conjecture 1).
The theorem below certifies six tasks with arbitrary integer periods. -/

namespace Conjectures.Pinwheel

/-- Each task occurs at some offset strictly below its deadline in every block
starting on an arbitrary integer day. Exactly one task is selected each day. -/
def Schedulable {n : ℕ} (period : Fin n → ℕ) : Prop :=
  ∃ schedule : ℤ → Fin n, ∀ (i : Fin n) (day : ℤ),
    ∃ offset : Fin (period i), schedule (day + (offset.val : ℤ)) = i

def density {n : ℕ} (period : Fin n → ℕ) : ℚ :=
  ∑ i, 1 / (period i : ℚ)

/-- The open minimum-period-five case. The first task has period exactly five. -/
def MinimumFiveConjecture : Prop :=
  ∀ (n : ℕ) (period : Fin (n + 1) → ℕ), Monotone period → period 0 = 5 →
    density period ≤ 13 / 15 → Schedulable period

theorem schedulable_mono {n : ℕ} {p q : Fin n → ℕ}
    (hp : Schedulable p) (hle : ∀ i, p i ≤ q i) : Schedulable q := by
  obtain ⟨schedule, hs⟩ := hp
  refine ⟨schedule, fun i day => ?_⟩
  obtain ⟨off, h⟩ := hs i day
  exact ⟨⟨off.val, lt_of_lt_of_le off.isLt (hle i)⟩, h⟩

/-- Checking one full cycle, with wraparound, certifies every integer start day. -/
private theorem schedulable_of_cycle {k L : ℕ} (p : Fin k → ℕ)
    (word : ZMod L → Fin k)
    (check : ∀ (i : Fin k) (r : ZMod L), ∃ off : Fin (p i),
      word (r + (off.val : ZMod L)) = i) : Schedulable p := by
  refine ⟨fun d => word (d : ZMod L), fun i day => ?_⟩
  obtain ⟨off, h⟩ := check i (day : ZMod L)
  exact ⟨off, by simpa using h⟩

/-- Numeric letters encode the six tasks in each printed cyclic word. -/
private def readWord {L : ℕ} (letters : List (Fin 6)) (r : ZMod L) : Fin 6 :=
  letters.getD r.val 0

-- CBADECBADF
private theorem cycle1 : Schedulable ![5, 5, 5, 5, 10, 10] :=
  schedulable_of_cycle _ (L := 10) (readWord [2, 1, 0, 3, 4, 2, 1, 0, 3, 5]) (by decide)

-- ABECFABDCEABFCD
private theorem cycle2 : Schedulable ![5, 5, 5, 8, 8, 8] :=
  schedulable_of_cycle _ (L := 15) (readWord [0, 1, 4, 2, 5, 0, 1, 3, 2, 4, 0, 1, 5, 2, 3]) (by decide)

-- DCABDCEABFDCABE
private theorem cycle3 : Schedulable ![5, 5, 6, 6, 8, 15] :=
  schedulable_of_cycle _ (L := 15) (readWord [3, 2, 0, 1, 3, 2, 4, 0, 1, 5, 3, 2, 0, 1, 4]) (by decide)

-- ECADBEACFDBAECDABF
private theorem cycle4 : Schedulable ![5, 6, 6, 7, 7, 9] :=
  schedulable_of_cycle _ (L := 18) (readWord [4, 2, 0, 3, 1, 4, 0, 2, 5, 3, 1, 0, 4, 2, 3, 0, 1, 5]) (by decide)

-- BDACBFEADBCAE
private theorem cycle5 : Schedulable ![5, 5, 7, 7, 7, 13] :=
  schedulable_of_cycle _ (L := 13) (readWord [1, 3, 0, 2, 1, 5, 4, 0, 3, 1, 2, 0, 4]) (by decide)

-- CEABFCDABECABD
private theorem cycle6 : Schedulable ![5, 5, 5, 7, 8, 14] :=
  schedulable_of_cycle _ (L := 14) (readWord [2, 4, 0, 1, 5, 2, 3, 0, 1, 4, 2, 0, 1, 3]) (by decide)

-- BFAECBDACEBFADCBEACD
private theorem cycle7 : Schedulable ![5, 5, 6, 7, 7, 10] :=
  schedulable_of_cycle _ (L := 20) (readWord [1, 5, 0, 4, 2, 1, 3, 0, 2, 4, 1, 5, 0, 3, 2, 1, 4, 0, 2, 3]) (by decide)

-- AEBCDAEABCDF
private theorem cycle8 : Schedulable ![5, 6, 6, 6, 7, 12] :=
  schedulable_of_cycle _ (L := 12) (readWord [0, 4, 1, 2, 3, 0, 4, 0, 1, 2, 3, 5]) (by decide)

private theorem reciprocal_bound {x m : ℕ} (hx : 0 < x) (h : x ≤ m) :
    (1 : ℚ) / (m : ℚ) ≤ 1 / (x : ℚ) :=
  one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast h)

/-- Eight periodic words suffice for all six-task instances in the conjecture. -/
theorem six_tasks (p : Fin 6 → ℕ) (ordered : Monotone p) (minimum : p 0 = 5)
    (budget : density p ≤ 13 / 15) : Schedulable p := by
  have h12 : p 0 ≤ p 1 := ordered (by decide : (0 : Fin 6) ≤ 1)
  have h23 : p 1 ≤ p 2 := ordered (by decide : (1 : Fin 6) ≤ 2)
  have h34 : p 2 ≤ p 3 := ordered (by decide : (2 : Fin 6) ≤ 3)
  have h45 : p 3 ≤ p 4 := ordered (by decide : (3 : Fin 6) ≤ 4)
  have h56 : p 4 ≤ p 5 := ordered (by decide : (4 : Fin 6) ≤ 5)
  have positive (i : Fin 6) : 0 < p i := by
    have h := ordered (Fin.zero_le i)
    omega
  by_cases box1 : 10 ≤ p 4
  · apply schedulable_mono cycle1
    intro i
    fin_cases i <;> simp <;> omega
  by_cases box2 : 8 ≤ p 3
  · apply schedulable_mono cycle2
    intro i
    fin_cases i <;> simp <;> omega
  by_cases box3 : 6 ≤ p 2 ∧ 8 ≤ p 4 ∧ 15 ≤ p 5
  · apply schedulable_mono cycle3
    intro i
    fin_cases i <;> simp <;> omega
  by_cases box4 : 6 ≤ p 1 ∧ 7 ≤ p 3 ∧ 9 ≤ p 5
  · apply schedulable_mono cycle4
    intro i
    fin_cases i <;> simp <;> omega
  by_cases box5 : 7 ≤ p 2 ∧ 13 ≤ p 5
  · apply schedulable_mono cycle5
    intro i
    fin_cases i <;> simp <;> omega
  by_cases box6 : 7 ≤ p 3 ∧ 8 ≤ p 4 ∧ 14 ≤ p 5
  · apply schedulable_mono cycle6
    intro i
    fin_cases i <;> simp <;> omega
  by_cases box7 : 6 ≤ p 2 ∧ 7 ≤ p 3 ∧ 10 ≤ p 5
  · apply schedulable_mono cycle7
    intro i
    fin_cases i <;> simp <;> omega
  by_cases box8 : 6 ≤ p 1 ∧ 7 ≤ p 4 ∧ 12 ≤ p 5
  · apply schedulable_mono cycle8
    intro i
    fin_cases i <;> simp <;> omega
  -- If every word fails, the sorted input lies below one of nine maximal
  -- excluded profiles. The symbol ∞ in the accompanying notes imposes no bound.
  have excluded :
      (p 3 ≤ 7 ∧ p 5 ≤ 8) ∨
      (p 3 ≤ 6 ∧ p 4 ≤ 9 ∧ p 5 ≤ 11) ∨
      (p 4 ≤ 6) ∨
      (p 1 ≤ 5 ∧ p 3 ≤ 7 ∧ p 5 ≤ 9) ∨
      (p 1 ≤ 5 ∧ p 3 ≤ 6 ∧ p 4 ≤ 9 ∧ p 5 ≤ 14) ∨
      (p 1 ≤ 5 ∧ p 3 ≤ 6 ∧ p 4 ≤ 7) ∨
      (p 2 ≤ 5 ∧ p 3 ≤ 7 ∧ p 4 ≤ 9 ∧ p 5 ≤ 13) ∨
      (p 2 ≤ 5 ∧ p 4 ≤ 7) ∨
      (p 2 ≤ 5 ∧ p 3 ≤ 6 ∧ p 4 ≤ 9) := by omega
  simp [density, Fin.sum_univ_succ, minimum] at budget
  rcases excluded with h | h | h | h | h | h | h | h | h
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 7 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 7 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 7 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 8 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 8 by omega)
    linarith
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 6 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 6 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 11 by omega)
    linarith
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 6 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 6 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 6 by omega)
    have bound5 : (0 : ℚ) < 1 / (p 5 : ℚ) := by
      have : (0 : ℚ) < (p 5 : ℚ) := by exact_mod_cast positive 5
      positivity
    linarith
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 7 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 7 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 9 by omega)
    linarith
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 6 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 14 by omega)
    linarith
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 6 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 7 by omega)
    have bound5 : (0 : ℚ) < 1 / (p 5 : ℚ) := by
      have : (0 : ℚ) < (p 5 : ℚ) := by exact_mod_cast positive 5
      positivity
    linarith
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 5 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 7 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 13 by omega)
    linarith
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 5 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 7 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 7 by omega)
    have bound5 : (0 : ℚ) < 1 / (p 5 : ℚ) := by
      have : (0 : ℚ) < (p 5 : ℚ) := by exact_mod_cast positive 5
      positivity
    linarith
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 5 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 : (0 : ℚ) < 1 / (p 5 : ℚ) := by
      have : (0 : ℚ) < (p 5 : ℚ) := by exact_mod_cast positive 5
      positivity
    linarith

#print axioms six_tasks

end Conjectures.Pinwheel
