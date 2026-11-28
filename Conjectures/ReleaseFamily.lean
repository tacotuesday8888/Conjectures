module

public import Conjectures.LonelyRunner
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

@[expose] public section

namespace Conjectures.Runner

/-- The moving speeds are 1 through p − 3, together with p and 2p − 2. -/
def releaseFamily (p : ℕ) : Finset ℕ :=
  Finset.Icc 1 (p - 3) ∪ {p, 2 * (p - 1)}

theorem releaseFamily_card {p : ℕ} (hp : 5 ≤ p) : (releaseFamily p).card + 1 = p := by
  have hne : p ≠ 2 * (p - 1) := by omega
  have hdis : Disjoint (Finset.Icc 1 (p - 3)) ({p, 2 * (p - 1)} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro v hv h
    have he := (Finset.mem_Icc.mp hv).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  unfold releaseFamily
  rw [Finset.card_union_of_disjoint hdis]
  simp [hne, Nat.card_Icc]
  omega

/-- A common time for all the moving speeds. The largest speed attains the
required distance exactly. -/
noncomputable def alternateRelease (p : ℕ) : ℝ :=
  ((2 * p + 1 : ℕ) : ℝ) / ((p : ℝ) * ((2 * (p - 1) : ℕ) : ℝ))

theorem releaseFamily_witness {p : ℕ} (hp : 5 ≤ p) :
    0 < alternateRelease p ∧
      ∀ v ∈ releaseFamily p, Apart (alternateRelease p) v (1 / (p : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 5 := ⟨p - 5, by omega⟩
  let p := k + 5
  let w := 2 * (k + 4)
  let b := 2 * p + 1
  have hw : 0 < w := by dsimp [w]; omega
  have hp' : 0 < p := by dsimp [p]; omega
  have hprev : k + 5 - 1 = k + 4 := by omega
  constructor
  · dsimp [alternateRelease]
    positivity
  intro v hv
  unfold alternateRelease
  rw [hprev]
  have hrem : w ≤ v * b % (p * w) ∧ v * b % (p * w) + w ≤ p * w := by
    simp only [releaseFamily, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hv
    rcases hv with ⟨hl, hh⟩ | rfl | rfl
    · have hlim : v ≤ k + 2 := by omega
      have hmul := Nat.mul_le_mul_right b hlim
      have hx : v * b + w ≤ p * w := by dsimp [b, p, w] at *; nlinarith
      have hlt : v * b < p * w := by omega
      rw [Nat.mod_eq_of_lt hlt]
      refine ⟨?_, hx⟩
      have h := Nat.mul_le_mul_right b hl
      dsimp [b, p, w] at *
      nlinarith
    · change w ≤ p * b % (p * w) ∧ p * b % (p * w) + w ≤ p * w
      have he : p * b = 3 * p + p * w := by dsimp [b, p, w]; ring
      have hlt : 3 * p < p * w := by dsimp [p, w]; nlinarith
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      dsimp [p, w]
      constructor <;> nlinarith
    · rw [hprev]
      change w ≤ w * b % (p * w) ∧ w * b % (p * w) + w ≤ p * w
      have he : w * b = w + (p * w) * 2 := by dsimp [b]; ring
      have hlt : w < p * w := by dsimp [p, w]; nlinarith
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      refine ⟨le_rfl, ?_⟩
      dsimp [p, w]
      nlinarith
  exact apart_of_remainder p w b v hp' hw hrem.1 hrem.2

private theorem small_mem {p v : ℕ} (h₁ : 0 < v) (h₂ : v ≤ p - 3) :
    v ∈ releaseFamily p :=
  Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h₁, h₂⟩)

private theorem last_mem (p : ℕ) : 2 * (p - 1) ∈ releaseFamily p := by
  simp [releaseFamily]

/-- Find a speed whose modular position lies strictly inside the forbidden arc
after moving from the anchor by −1/p². -/
private theorem blocking_residue {p : ℕ} (hp : 5 ≤ p) (a : ZMod p) :
    ∃ v ∈ releaseFamily p, ∃ r : ℕ, a * v = r ∧
      -(p : ℤ) < (r : ℤ) * p - v ∧ (r : ℤ) * p - v < p := by
  let : NeZero p := ⟨by omega⟩
  let : Fact (1 < p) := ⟨by omega⟩
  by_cases hi : Function.Injective (fun x : ZMod p => a * x)
  · obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi 1
    change a * x = 1 at hx
    have hpos : 0 < x.val := ZMod.val_pos.mpr (by
      intro h
      rw [h, mul_zero] at hx
      exact zero_ne_one hx)
    have hlt := x.val_lt
    have hre : a * (x.val : ZMod p) = 1 := by simpa only [ZMod.natCast_zmod_val] using hx
    by_cases hsmall : x.val ≤ p - 3
    · refine ⟨x.val, small_mem hpos hsmall, 1, ?_, ?_, ?_⟩ <;> first | simpa using hre | omega
    by_cases hpen : x.val = p - 2
    · have hlast : 2 * (p - 1) = p + x.val := by omega
      refine ⟨2 * (p - 1), last_mem p, 1, ?_, ?_, ?_⟩
      · rw [hlast, Nat.cast_add, ZMod.natCast_self, zero_add]
        simpa only [Nat.cast_one] using hre
      all_goals omega
    · have hlast : 2 * (p - 1) = x.val + x.val := by omega
      refine ⟨2 * (p - 1), last_mem p, 2, ?_, ?_, ?_⟩
      · rw [hlast, Nat.cast_add, mul_add, hre]
        norm_num
      all_goals omega
  · obtain ⟨x, y, hxy, hn⟩ := Function.not_injective_iff.mp hi
    let d := x - y
    have hpos : 0 < d.val := ZMod.val_pos.mpr (sub_ne_zero.mpr hn)
    have hlt := d.val_lt
    have hzero : a * d = 0 := by
      change a * (x - y) = 0
      rw [mul_sub, sub_eq_zero]
      exact hxy
    by_cases hsmall : d.val ≤ p - 3
    · refine ⟨d.val, small_mem hpos hsmall, 0, ?_, ?_, ?_⟩
      · simpa only [ZMod.natCast_zmod_val, Nat.cast_zero] using hzero
      all_goals omega
    · have h₁ : 0 < p - d.val := by omega
      have h₂ : p - d.val ≤ p - 3 := by omega
      refine ⟨p - d.val, small_mem h₁ h₂, 0, ?_, ?_, ?_⟩
      · rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val,
          mul_neg, hzero, neg_zero, Nat.cast_zero]
      all_goals omega

private theorem negative_release_blocked {p : ℕ} (hp : 5 ≤ p) (a : ℤ) :
    ∃ v ∈ releaseFamily p,
      ¬Apart ((a : ℝ) / p - 1 / ((p : ℝ) * p)) v (1 / (p : ℝ)) := by
  obtain ⟨v, hv, r, hr, hlo, hhi⟩ := blocking_residue hp (a : ZMod p)
  have hc : ((a * v - r : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hr
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  have hqr : (a : ℝ) * v - r = p * q := by exact_mod_cast hq
  have hpr : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hd : 0 < (p : ℝ) * p := mul_pos hpr hpr
  have hlr : -(p : ℝ) < (r : ℝ) * p - v := by exact_mod_cast hlo
  have hhr : (r : ℝ) * p - v < p := by exact_mod_cast hhi
  refine ⟨v, hv, ?_⟩
  intro good
  have h := good q
  have he : (v : ℝ) * ((a : ℝ) / p - 1 / ((p : ℝ) * p)) - q =
      ((r : ℝ) * p - v) / ((p : ℝ) * p) := by
    field_simp
    linear_combination (p : ℝ) * hqr
  rw [he, abs_div, abs_of_pos hd] at h
  have hbound : |(r : ℝ) * p - v| < p := abs_lt.mpr ⟨hlr, hhr⟩
  have hn : (p : ℝ) / ((p : ℝ) * p) = 1 / (p : ℝ) := by field_simp
  rw [← hn] at h
  exact (not_le_of_gt hbound) ((div_le_div_iff_of_pos_right hd).mp h)

/-- Both first release times fail for every integer anchor and every p ≥ 5. -/
theorem releaseFamily_first_releases_fail {p : ℕ} (hp : 5 ≤ p) (a : ℤ) :
    (∃ v ∈ releaseFamily p,
      ¬Apart ((a : ℝ) / p - 1 / ((p : ℝ) * p)) v (1 / (p : ℝ))) ∧
    (∃ v ∈ releaseFamily p,
      ¬Apart ((a : ℝ) / p + 1 / ((p : ℝ) * p)) v (1 / (p : ℝ))) := by
  refine ⟨negative_release_blocked hp a, ?_⟩
  obtain ⟨v, hv, hneg⟩ := negative_release_blocked hp (-a)
  refine ⟨v, hv, ?_⟩
  intro h
  apply hneg
  intro z
  have hh := h (-z)
  rw [Int.cast_neg, sub_neg_eq_add] at hh
  rw [Int.cast_neg]
  have he : (v : ℝ) * (-(a : ℝ) / p - 1 / ((p : ℝ) * p)) - z =
      -((v : ℝ) * ((a : ℝ) / p + 1 / ((p : ℝ) * p)) + z) := by ring
  rwa [he, abs_neg]

/-- The exact maximum clearance is 1/(p−2). At that denominator the two
exceptional speeds both have remainder two. The consecutive speeds give the
matching upper bound by Dirichlet's approximation theorem. -/
theorem releaseFamily_exact {p : ℕ} (hp : 5 ≤ p) :
    (∀ v ∈ releaseFamily p, Apart (1 / ((p - 2 : ℕ) : ℝ)) v (1 / ((p - 2 : ℕ) : ℝ))) ∧
    ∀ t δ : ℝ, (∀ v ∈ releaseFamily p, Apart t v δ) → δ ≤ 1 / ((p - 2 : ℕ) : ℝ) := by
  let q := p - 2
  have hq : 2 < q := by dsimp [q]; omega
  constructor
  · intro v hv
    have hres : 0 < v % q := by
      simp only [releaseFamily, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with ⟨hl, hh⟩ | rfl | rfl
      · rw [Nat.mod_eq_of_lt (show v < q by dsimp [q]; omega)]
        exact hl
      · have he : v = 2 + q := by dsimp [q]; omega
        rw [congrArg (fun n => n % q) he, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
        decide
      · have he : 2 * (p - 1) = 2 + q * 2 := by dsimp [q]; omega
        rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
        decide
    have hhi := Nat.mod_lt v (show 0 < q by omega)
    have h := apart_of_remainder q 1 1 v (by omega) (by decide)
      (by simpa using (show 1 ≤ v % q by omega)) (by simpa using hhi)
    simpa [q] using h
  · intro t δ h
    obtain ⟨v, hv, hv', hnear⟩ :=
      Real.exists_nat_abs_mul_sub_round_le t (show 0 < p - 3 by omega)
    have hd := (h v (small_mem hv hv') _).trans hnear
    have he : ((p - 3 : ℕ) : ℝ) + 1 = ((p - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show p - 3 + 1 = p - 2 by omega)
    rwa [he] at hd

#print axioms releaseFamily_exact
#print axioms releaseFamily_first_releases_fail
#print axioms releaseFamily_card
#print axioms releaseFamily_witness

end Conjectures.Runner
