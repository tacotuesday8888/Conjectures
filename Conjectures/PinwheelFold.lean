module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Necessary conditions on the last fold of the two smallest task densities.
The coordinates may be relabeled. Here the newly folded coordinate is at index zero.
The original potential is the sum of all densities minus their least value. -/

@[expose] public section

namespace Conjectures.Pinwheel.Fold

noncomputable def potential {n : ℕ} (d : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, d i) - Finset.univ.inf' Finset.univ_nonempty d

/-- With the two smallest coordinates first, the target sum less half of its
new coordinate equals the potential of the source. -/
theorem last_fold_identity {n : ℕ} (a b : ℝ) (r : Fin n → ℝ)
    (hab : a ≤ b) (hbr : ∀ i, b ≤ r i) :
    (∑ i, (Fin.cons (2 * b) r : Fin (n + 1) → ℝ) i) - (2 * b) / 2 =
      potential (Fin.cons a (Fin.cons b r)) := by
  let source : Fin (n + 2) → ℝ := Fin.cons a (Fin.cons b r)
  have least : Finset.univ.inf' Finset.univ_nonempty source = a := by
    apply le_antisymm
    · exact Finset.inf'_le source (Finset.mem_univ 0)
    · apply Finset.le_inf'
      intro i _
      induction i using Fin.cases with
      | zero => exact le_rfl
      | succ j =>
        induction j using Fin.cases with
        | zero => exact hab
        | succ k => exact hab.trans (hbr k)
  change _ = (∑ i, source i) - _
  rw [least]
  simp only [source, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  linarith

/-- With at least ten input tasks, the new density is at most 26/135.
This is strictly below 1/5 even at the full potential budget. -/
theorem folded_density_bound {n : ℕ} (hn : 8 ≤ n) (a b : ℝ) (r : Fin n → ℝ)
    (hab : a ≤ b) (hb : 0 ≤ b) (hbr : ∀ i, b ≤ r i)
    (budget : potential (Fin.cons a (Fin.cons b r)) ≤ 13 / 15) :
    2 * b ≤ 26 / 135 := by
  rw [← last_fold_identity a b r hab hbr] at budget
  rw [Fin.sum_univ_succ] at budget
  simp only [Fin.cons_zero, Fin.cons_succ] at budget
  have sumBound : (∑ _ : Fin n, b) ≤ ∑ i, r i := Finset.sum_le_sum fun i _ => hbr i
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at sumBound
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right hn' hb
  linarith

/-- An input with maximum density exactly 1/5 retains that maximum after the
fold, on a coordinate other than the new one. -/
theorem preserves_fifth {n : ℕ} (hn : 8 ≤ n) (a b : ℝ) (r : Fin n → ℝ)
    (hab : a ≤ b) (hb : 0 ≤ b) (hbr : ∀ i, b ≤ r i)
    (budget : potential (Fin.cons a (Fin.cons b r)) ≤ 13 / 15)
    (cap : ∀ i, (Fin.cons a (Fin.cons b r) : Fin (n + 2) → ℝ) i ≤ 1 / 5)
    (attained : ∃ i, (Fin.cons a (Fin.cons b r) : Fin (n + 2) → ℝ) i = 1 / 5) :
    (∀ i, (Fin.cons (2 * b) r : Fin (n + 1) → ℝ) i ≤ 1 / 5) ∧
      ∃ j : Fin n, r j = 1 / 5 := by
  have bound := folded_density_bound hn a b r hab hb hbr budget
  constructor
  · intro i
    induction i using Fin.cases with
    | zero =>
      change 2 * b ≤ 1 / 5
      linarith
    | succ j => exact cap j.succ.succ
  · simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ] at attained
    rcases attained with h | h | h
    · exfalso
      linarith
    · exfalso
      linarith
    · exact h

/-- Each target reached by a fold at the specified budget has a coordinate
strictly below 1/5 whose removal at half weight restores the budget. -/
def LastFoldBound {n : ℕ} (d : Fin n → ℝ) : Prop :=
  ∃ i, d i < 1 / 5 ∧ (∑ j, d j) - d i / 2 ≤ 13 / 15

/-- Reordering the tasks preserves the necessary last-fold condition. -/
theorem last_fold_bound_reindex {n : ℕ} (d : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    LastFoldBound (d ∘ e) ↔ LastFoldBound d := by
  unfold LastFoldBound
  simp only [Function.comp_apply, Equiv.sum_comp e d]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, by simpa using hi⟩

theorem last_fold_bound {n : ℕ} (hn : 8 ≤ n) (a b : ℝ) (r : Fin n → ℝ)
    (hab : a ≤ b) (hb : 0 ≤ b) (hbr : ∀ i, b ≤ r i)
    (budget : potential (Fin.cons a (Fin.cons b r)) ≤ 13 / 15) :
    LastFoldBound (Fin.cons (2 * b) r) := by
  have bound := folded_density_bound hn a b r hab hb hbr budget
  refine ⟨0, ?_, ?_⟩
  · change 2 * b < 1 / 5
    linarith
  · exact (last_fold_identity a b r hab hbr).le.trans budget

/-- For a specified new coordinate, these two inequalities describe exactly
which positive target vectors have a one-step predecessor within a potential
budget. The initial total-density constraint is stronger than this budget. -/
theorem has_predecessor_iff {n : ℕ} (s budget : ℝ) (hs : 0 < s) (r : Fin n → ℝ) :
    (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ (∀ i, b ≤ r i) ∧ 2 * b = s ∧
      potential (Fin.cons a (Fin.cons b r)) ≤ budget) ↔
    (∀ i, s / 2 ≤ r i) ∧ (∑ i, (Fin.cons s r : Fin (n + 1) → ℝ) i) - s / 2 ≤ budget := by
  constructor
  · rintro ⟨a, b, _, hab, hbr, rfl, hbudget⟩
    refine ⟨?_, (last_fold_identity a b r hab hbr).le.trans hbudget⟩
    intro i
    linarith [hbr i]
  · rintro ⟨hbr, hbudget⟩
    have twice : 2 * (s / 2) = s := by linarith
    refine ⟨s / 2, s / 2, half_pos hs, le_rfl, hbr, twice, ?_⟩
    rw [← last_fold_identity _ _ r le_rfl hbr, twice]
    exact hbudget

/-- Nine task densities for periods 7,9,9,10,10,10,10,10,10. -/
noncomputable def sevenExample : Fin 9 → ℝ :=
  ![1/7, 1/9, 1/9, 1/10, 1/10, 1/10, 1/10, 1/10, 1/10]

/-- Nine task densities for periods 5,8,10,11,11,11,11,13,13. -/
noncomputable def fiveExample : Fin 9 → ℝ :=
  ![1/5, 1/8, 1/10, 1/11, 1/11, 1/11, 1/11, 1/13, 1/13]

/-- Even the largest possible split in the first example leaves the source
potential at least 563/630, which exceeds 13/15. -/
theorem seven_example_excluded : ¬ LastFoldBound sevenExample := by
  rintro ⟨i, _, hs⟩
  have total : (∑ j, sevenExample j) = 304 / 315 := by
    norm_num [sevenExample, Fin.sum_univ_succ]
  have largest : sevenExample i ≤ 1 / 7 := by fin_cases i <;> norm_num [sevenExample]
  rw [total] at hs
  have lower : (563 / 630 : ℝ) ≤ 304 / 315 - sevenExample i / 2 := by linarith
  linarith

/-- The unique 1/5 coordinate cannot be the folded coordinate. Splitting any
other coordinate leaves the source potential at least 10067/11440. -/
theorem five_example_excluded : ¬ LastFoldBound fiveExample := by
  rintro ⟨i, hi, hs⟩
  have total : (∑ j, fiveExample j) = 5391 / 5720 := by
    norm_num [fiveExample, Fin.sum_univ_succ]
  have eligible : fiveExample i ≤ 1 / 8 := by
    fin_cases i <;> norm_num [fiveExample] at *
  rw [total] at hs
  have lower : (10067 / 11440 : ℝ) ≤ 5391 / 5720 - fiveExample i / 2 := by linarith
  linarith

#print axioms last_fold_identity
#print axioms folded_density_bound
#print axioms preserves_fifth
#print axioms last_fold_bound
#print axioms has_predecessor_iff
#print axioms last_fold_bound_reindex
#print axioms seven_example_excluded
#print axioms five_example_excluded

end Conjectures.Pinwheel.Fold
