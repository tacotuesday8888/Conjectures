module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Conjectures.PrimeAnchors

@[expose] public section

namespace Conjectures.Runner

/-- Every integer is at least the specified distance from the runner. -/
def Apart (t : ℝ) (v : ℕ) (δ : ℝ) : Prop := ∀ z : ℤ, δ ≤ |(v : ℝ) * t - z|

/-- The ordinary integer-speed formulation, with one additional stationary runner. -/
def LonelyRunner : Prop :=
  ∀ V : Finset ℕ, V.Nonempty → 0 ∉ V →
    ∃ t : ℝ, 0 < t ∧ ∀ v ∈ V, Apart t v (1 / ((V.card : ℝ) + 1))

private theorem between_integers {x δ : ℝ} (k : ℤ)
    (hl : (k : ℝ) + δ ≤ x) (hu : x ≤ (k : ℝ) + 1 - δ) :
    ∀ z : ℤ, δ ≤ |x - z| := by
  intro z
  by_cases h : z ≤ k
  · have h' : (z : ℝ) ≤ k := by exact_mod_cast h
    exact (by linarith : δ ≤ x - z).trans (le_abs_self _)
  · have hz : k + 1 ≤ z := by omega
    have hz' : (k : ℝ) + 1 ≤ z := by exact_mod_cast hz
    exact (by linarith : δ ≤ -(x - z)).trans (neg_le_abs _)

/-- Shifting a rational time to the left rescues multiples of the denominator.
The second disjunct certifies that a nonmultiple stays inside its safe interval. -/
theorem released_anchor {N w a : ℕ} (hN : 0 < N) (hw : 0 < w)
    (V : Finset ℕ)
    (h : ∀ v ∈ V, (N ∣ v ∧ w ≤ v ∧ v ≤ (N - 1) * w) ∨
      (w + v ≤ (a * v % N) * w ∧ a * v % N ≤ N - 1)) :
    ∀ v ∈ V, Apart ((a : ℝ) / N - 1 / ((N : ℝ) * w)) v (1 / (N : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hn1 : 1 ≤ N := hN
  intro v hv
  let q := a * v / N
  let r := a * v % N
  have hdiv : r + N * q = a * v := Nat.mod_add_div _ _
  have hd : (r : ℝ) + (N : ℝ) * q = (a : ℝ) * v := by exact_mod_cast hdiv
  have hx : (v : ℝ) * ((a : ℝ) / N - 1 / ((N : ℝ) * w)) =
      (q : ℝ) + ((r : ℝ) * w - v) / ((N : ℝ) * w) := by
    field_simp
    linear_combination -(w : ℝ) * hd
  unfold Apart
  rw [hx]
  rcases h v hv with ⟨hm, hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have hr : r = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hm a)
    have h1 : (w : ℝ) ≤ v := by exact_mod_cast hlo
    have h2 : (v : ℝ) ≤ ((N : ℝ) - 1) * w := by
      have hc : (v : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * w := by exact_mod_cast hhi
      simpa [Nat.cast_sub hn1] using hc
    rw [hr]
    apply between_integers ((q : ℤ) - 1)
    · push_cast
      field_simp
      nlinarith
    · push_cast
      field_simp
      linarith
  · have h1 : (w : ℝ) + v ≤ (r : ℝ) * w := by exact_mod_cast hlo
    have hr : r < N := Nat.mod_lt _ hN
    have hr1 : r + 1 ≤ N := hr
    have h2 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr1
    have hu := mul_le_mul_of_nonneg_right h2 hw'.le
    apply between_integers (q : ℤ)
    · push_cast
      field_simp
      linarith
    · push_cast
      field_simp
      nlinarith

/-- Prime-sized configurations with a small count of forbidden residues have a lonely time. -/
theorem prime_family {p w : ℕ} (hp : p.Prime) (hw : 1 < w) (V : Finset ℕ)
    (hcard : V.card + 1 = p)
    (hm : ∀ v ∈ V, p ∣ v → w ≤ v ∧ v ≤ (p - 1) * w)
    (hb : ∑ v ∈ V.filter (fun v => ¬p ∣ v), (v ⌈/⌉ w) < p - 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ v ∈ V, Apart t v (1 / ((V.card : ℝ) + 1)) := by
  obtain ⟨a, ha, _, hgood⟩ := exists_prime_anchor hp (by omega) V hb
  have hN : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hW : (1 : ℝ) < w := by exact_mod_cast hw
  have hA : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨(a : ℝ) / p - 1 / ((p : ℝ) * w), ?_, ?_⟩
  · have hprod := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ w)
    field_simp
    linarith
  · have hc : (V.card : ℝ) + 1 = p := by exact_mod_cast hcard
    rw [hc]
    apply released_anchor hp.pos (by omega) V
    intro v hv
    by_cases hm' : p ∣ v
    · exact Or.inl ⟨hm', hm v hv hm'⟩
    · exact Or.inr ⟨hgood v hv hm', by have := Nat.mod_lt (a * v) hp.pos; omega⟩

/-- Check a rational time with natural-number remainders at its exact denominator. -/
theorem apart_of_remainder (p w b v : ℕ) (hp : 0 < p) (hw : 0 < w)
    (lo : w ≤ v * b % (p * w)) (hi : v * b % (p * w) + w ≤ p * w) :
    Apart ((b : ℝ) / ((p : ℝ) * w)) v (1 / (p : ℝ)) := by
  let q := v * b / (p * w)
  let r := v * b % (p * w)
  have hdiv : r + (p * w) * q = v * b := Nat.mod_add_div _ _
  have he : (r : ℝ) + ((p : ℝ) * w) * q = (v : ℝ) * b := by exact_mod_cast hdiv
  have hl : (w : ℝ) ≤ r := by exact_mod_cast lo
  have hh : (r : ℝ) + w ≤ (p : ℝ) * w := by exact_mod_cast hi
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  unfold Apart
  apply between_integers (q : ℤ)
  · push_cast
    field_simp
    nlinarith
  · push_cast
    field_simp
    nlinarith

/-- Nineteen total runners, with three moving speeds divisible by nineteen. -/
theorem nineteen_witness :
    ∀ v ∈ (Finset.Icc 1 13 ∪ {38, 41, 55, 57, 76} : Finset ℕ),
      Apart (227 / 722) v (1 / 19) := by
  let V : Finset ℕ := Finset.Icc 1 13 ∪ {38, 41, 55, 57, 76}
  have hc : ∀ v ∈ V, 38 ≤ v * 227 % (19 * 38) ∧ v * 227 % (19 * 38) + 38 ≤ 19 * 38 := by
    decide
  intro v hv
  obtain ⟨lo, hi⟩ := hc v hv
  have h := apart_of_remainder 19 38 227 v (by decide) (by decide) lo hi
  norm_num only [Nat.cast_ofNat, show (19 : ℝ) * 38 = 722 by norm_num] at h
  exact h

#print axioms apart_of_remainder
#print axioms nineteen_witness
#print axioms released_anchor
#print axioms prime_family

end Conjectures.Runner
