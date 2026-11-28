module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Integer pinwheel scheduling with minimum period five (Kawamura 2025, Conjecture 1).
The theorem below certifies six tasks with arbitrary integer periods. -/

@[expose] public section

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

/-- Round robin works when no period is shorter than the number of tasks. -/
theorem round_robin {n : ℕ} (p : Fin (n + 1) → ℕ) (fits : ∀ i, n + 1 ≤ p i) :
    Schedulable p := by
  apply schedulable_mono (p := fun _ => n + 1) _ fits
  apply schedulable_of_cycle (L := n + 1) _ (fun r => r)
  intro i r
  let target : ZMod (n + 1) := i
  let gap := target - r
  refine ⟨⟨gap.val, ZMod.val_lt gap⟩, ?_⟩
  change r + (gap.val : ZMod (n + 1)) = target
  rw [ZMod.natCast_zmod_val]
  exact add_sub_cancel r target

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
    norm_num [one_div] at budget bound1 bound2 bound3 bound4 bound5
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 6 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 6 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 11 by omega)
    norm_num [one_div] at budget bound1 bound2 bound3 bound4 bound5
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 6 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 6 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 6 by omega)
    have bound5 : (0 : ℚ) < 1 / (p 5 : ℚ) := by
      have : (0 : ℚ) < (p 5 : ℚ) := by exact_mod_cast positive 5
      positivity
    rw [one_div] at bound5
    norm_num [one_div] at budget bound1 bound2 bound3 bound4
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 7 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 7 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 9 by omega)
    norm_num [one_div] at budget bound1 bound2 bound3 bound4 bound5
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 6 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 14 by omega)
    norm_num [one_div] at budget bound1 bound2 bound3 bound4 bound5
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 6 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 7 by omega)
    have bound5 : (0 : ℚ) < 1 / (p 5 : ℚ) := by
      have : (0 : ℚ) < (p 5 : ℚ) := by exact_mod_cast positive 5
      positivity
    rw [one_div] at bound5
    norm_num [one_div] at budget bound1 bound2 bound3 bound4
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 5 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 7 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 := reciprocal_bound (positive 5) (show p 5 ≤ 13 by omega)
    norm_num [one_div] at budget bound1 bound2 bound3 bound4 bound5
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 5 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 7 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 7 by omega)
    have bound5 : (0 : ℚ) < 1 / (p 5 : ℚ) := by
      have : (0 : ℚ) < (p 5 : ℚ) := by exact_mod_cast positive 5
      positivity
    rw [one_div] at bound5
    norm_num [one_div] at budget bound1 bound2 bound3 bound4
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]
  · have bound1 := reciprocal_bound (positive 1) (show p 1 ≤ 5 by omega)
    have bound2 := reciprocal_bound (positive 2) (show p 2 ≤ 5 by omega)
    have bound3 := reciprocal_bound (positive 3) (show p 3 ≤ 6 by omega)
    have bound4 := reciprocal_bound (positive 4) (show p 4 ≤ 9 by omega)
    have bound5 : (0 : ℚ) < 1 / (p 5 : ℚ) := by
      have : (0 : ℚ) < (p 5 : ℚ) := by exact_mod_cast positive 5
      positivity
    rw [one_div] at bound5
    norm_num [one_div] at budget bound1 bound2 bound3 bound4
    linarith only [budget, bound1, bound2, bound3, bound4, bound5]

/-- The full minimum-five statement for every nonempty instance of size at most six. -/
theorem at_most_six_tasks {n : ℕ} (p : Fin (n + 1) → ℕ) (size : n + 1 ≤ 6)
    (ordered : Monotone p) (minimum : p 0 = 5) (budget : density p ≤ 13 / 15) :
    Schedulable p := by
  by_cases six : n = 5
  · subst n
    exact six_tasks p ordered minimum budget
  · apply round_robin
    intro i
    have := ordered (Fin.zero_le i)
    omega

/-- Kawamura's sharpness family (2025, p. 356). For positive `M` its density is
13/15 + 1/M. A six-day block containing all six tasks must have distinct entries,
but a suitably chosen such block contains two executions of the period-five task. -/
theorem sharpness_family (M : ℕ) : ¬ Schedulable ![5, 6, 6, 6, 6, M] := by
  rintro ⟨s, hs⟩
  obtain ⟨offF, hF⟩ := hs 5 0
  let d : ℤ := offF.val
  have atF : s d = 5 := by simpa [d] using hF
  obtain ⟨offA, hA⟩ := hs 0 (d - 5)
  have aShort : offA.val < 5 := offA.isLt
  let t : ℤ := d - 5 + offA.val
  have atA : s t = 0 := hA
  have near : 0 ≤ d - t ∧ d - t < 6 := by dsimp [t]; omega
  let window (j : Fin 6) := s (t + (j.val : ℤ))
  have covers : Function.Surjective window := by
    intro i
    by_cases last : i = 5
    · subst i
      refine ⟨⟨(d - t).toNat, by omega⟩, ?_⟩
      change s (t + ↑(d - t).toNat) = 5
      have eq : t + ↑(d - t).toNat = d := by omega
      rwa [eq]
    · have bound : (![5, 6, 6, 6, 6, M] : Fin 6 → ℕ) i ≤ 6 := by
        fin_cases i <;> simp_all
      obtain ⟨off, h⟩ := hs i t
      exact ⟨⟨off.val, lt_of_lt_of_le off.isLt bound⟩, h⟩
  have unique : Function.Injective window := Finite.injective_iff_surjective.mpr covers
  obtain ⟨again, hAgain⟩ := hs 0 (t + 1)
  have isShort : again.val < 5 := again.isLt
  let j : Fin 6 := ⟨again.val + 1, by omega⟩
  have first : window 0 = 0 := by simpa [window] using atA
  have second : window j = 0 := by
    change s (t + ((again.val + 1 : ℕ) : ℤ)) = 0
    have date : t + ((again.val + 1 : ℕ) : ℤ) = t + 1 + again.val := by omega
    rwa [date]
  have same := congrArg Fin.val (unique (first.trans second.symm))
  change 0 = again.val + 1 at same
  omega

/-- Reserve the multiples of five for a new task. The remaining integer days,
in increasing order, have indices `r` and dates `r + r / 4 + 1`. -/
theorem reserve_every_fifth {n : ℕ} (p : Fin n → ℕ)
    (available : Schedulable (fun i => 4 * p i / 5)) :
    Schedulable (Fin.cons 5 p) := by
  obtain ⟨s, hs⟩ := available
  let schedule (day : ℤ) : Fin (n + 1) :=
    if day % 5 = 0 then 0 else (s (4 * day / 5)).succ
  refine ⟨schedule, fun i day => ?_⟩
  induction i using Fin.cases with
  | zero =>
    let shift := ((-day) % 5).toNat
    have fits : shift < 5 := by dsimp [shift]; omega
    refine ⟨⟨shift, fits⟩, ?_⟩
    change schedule (day + (shift : ℤ)) = 0
    have reserved : (day + (shift : ℤ)) % 5 = 0 := by dsimp [shift]; omega
    simp [schedule, reserved]
  | succ j =>
    obtain ⟨k, hk⟩ := hs j (4 * day / 5)
    let r : ℤ := 4 * day / 5 + (k.val : ℤ)
    let t : ℤ := r + r / 4 + 1
    have hklen := k.isLt
    change k.val < 4 * p j / 5 at hklen
    have between : day ≤ t ∧ t < day + (p j : ℤ) := by dsimp [t, r]; omega
    have free : t % 5 ≠ 0 := by dsimp [t]; omega
    have index : 4 * t / 5 = r := by dsimp [t]; omega
    let shift := (t - day).toNat
    have fits : shift < p j := by dsimp [shift]; omega
    have sameDay : day + (shift : ℤ) = t := by dsimp [shift]; omega
    refine ⟨⟨shift, fits⟩, ?_⟩
    change schedule (day + (shift : ℤ)) = j.succ
    rw [sameDay]
    simpa [schedule, free, index, r] using congrArg Fin.succ hk

/-- For periods outside the finite rounding obstruction, removing every fifth
day increases the total density by a factor of at most 51/40. -/
private theorem rate_after_reservation {a : ℕ} (pos : 0 < a)
    (ratio : 40 * a ≤ 51 * (4 * a / 5)) :
    (1 : ℚ) / ((4 * a / 5 : ℕ) : ℚ) ≤ (51 / 40) * (1 / (a : ℚ)) := by
  have pos' : 0 < 4 * a / 5 := by omega
  have hq : (0 : ℚ) < ((4 * a / 5 : ℕ) : ℚ) := by exact_mod_cast pos'
  have ha : (0 : ℚ) < (a : ℚ) := by exact_mod_cast pos
  calc
    _ ≤ (51 : ℚ) / (40 * (a : ℚ)) := by
      apply (div_le_div_iff₀ hq (by positivity)).2
      simpa only [one_mul] using
        (show (40 : ℚ) * (a : ℚ) ≤ 51 * ((4 * a / 5 : ℕ) : ℚ) by exact_mod_cast ratio)
    _ = _ := by rw [← div_div]; ring

/-- Beyond 46 the rounding inequality always holds, regardless of residue. -/
theorem rounding_from_47 {a : ℕ} (ha : 47 ≤ a) : 40 * a ≤ 51 * (4 * a / 5) := by
  have cases : a = 47 ∨ a = 48 ∨ a = 49 ∨ a = 50 ∨ 51 ≤ a := by omega
  rcases cases with rfl | rfl | rfl | rfl | large <;> omega

/-- A reduction to the published 17/20 schedulability theorem. The external
theorem is an explicit premise. The result applies to any number of remaining tasks. -/
theorem reduce_to_seventeen_twentieths {n : ℕ} (p : Fin (n + 1) → ℕ)
    (all_schedulable : ∀ q : Fin (n + 1) → ℕ, (∀ i, 4 ≤ q i) →
      density q ≤ 17 / 20 → Schedulable q)
    (periods : ∀ i, 5 ≤ p i)
    (rounding : ∀ i, 40 * p i ≤ 51 * (4 * p i / 5))
    (budget : density (Fin.cons 5 p) ≤ 13 / 15) : Schedulable (Fin.cons 5 p) := by
  apply reserve_every_fifth
  apply all_schedulable
  · intro i
    have := periods i
    omega
  · have sumBound : density (fun i => 4 * p i / 5) ≤ (51 / 40) * density p := by
      unfold density
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => rate_after_reservation (by have := periods i; omega) (rounding i))
    have total : (1 : ℚ) / 5 + density p ≤ 13 / 15 := by
      simpa [density, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using budget
    linarith

/-- Thus a counterexample with all further periods at least 47 would contradict
the minimum-four 17/20 theorem of Fujiwara, Gutowski, Ouchi and Wolff. -/
theorem reduce_when_others_at_least_47 {n : ℕ} (p : Fin (n + 1) → ℕ)
    (all_schedulable : ∀ q : Fin (n + 1) → ℕ, (∀ i, 4 ≤ q i) →
      density q ≤ 17 / 20 → Schedulable q)
    (long_periods : ∀ i, 47 ≤ p i)
    (budget : density (Fin.cons 5 p) ≤ 13 / 15) : Schedulable (Fin.cons 5 p) :=
  reduce_to_seventeen_twentieths p all_schedulable
    (fun i => by have := long_periods i; omega)
    (fun i => rounding_from_47 (long_periods i)) budget

#print axioms reduce_when_others_at_least_47
#print axioms reserve_every_fifth
#print axioms rounding_from_47
#print axioms reduce_to_seventeen_twentieths

#print axioms at_most_six_tasks
#print axioms sharpness_family
#print axioms round_robin
#print axioms six_tasks

end Conjectures.Pinwheel
