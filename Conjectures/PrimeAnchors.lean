module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Conjectures.Runner

private def forbidden (p v b : ℕ) : Finset ℕ :=
  (Finset.Ico 1 p).filter fun a => (a * v) % p ≤ b

private theorem card_forbidden_le {p v : ℕ} (hp : p.Prime) (hv : ¬p ∣ v) (b : ℕ) :
    (forbidden p v b).card ≤ b := by
  have bound : (forbidden p v b).card ≤ (Finset.Icc 1 b).card := by
    apply Finset.card_le_card_of_injOn (fun a => (a * v) % p)
    · intro a ha
      obtain ⟨haI, hab⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha1, hap⟩ := Finset.mem_Ico.mp haI
      refine Finset.mem_Icc.mpr ⟨?_, hab⟩
      have h0 : (a * v) % p ≠ 0 := by
        intro heq
        have hdiv : p ∣ a := (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero heq)).resolve_right hv
        exact (Nat.not_dvd_of_pos_of_lt (by omega) hap) hdiv
      exact Nat.pos_of_ne_zero h0
    · intro a ha c hc heq
      have haI := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
      have hcI := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1).2
      have hmod : a * v ≡ c * v [MOD p] := heq
      exact (hmod.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hv)).eq_of_lt_of_lt haI hcI
  simpa using bound

/-- The nonmultiples of a prime each forbid at most `⌈v / w⌉` possible anchors.
If their total budget is below the number of anchors, one anchor works for all of them. -/
theorem exists_prime_anchor {p w : ℕ} (hp : p.Prime) (hw : 0 < w) (speeds : Finset ℕ)
    (hbudget : ∑ v ∈ speeds.filter (fun v => ¬p ∣ v), (v ⌈/⌉ w) < p - 1) :
    ∃ a, 1 ≤ a ∧ a < p ∧ ∀ v ∈ speeds, ¬p ∣ v →
      w + v ≤ ((a * v) % p) * w := by
  let regular := speeds.filter fun v => ¬p ∣ v
  let bad := regular.biUnion fun v => forbidden p v (v ⌈/⌉ w)
  have hcount : bad.card ≤ ∑ v ∈ regular, (v ⌈/⌉ w) := by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun v hv => card_forbidden_le hp (Finset.mem_filter.mp hv).2 _
  have hlt : bad.card < (Finset.Ico 1 p).card := by
    simpa using hcount.trans_lt hbudget
  obtain ⟨a, ha, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨ha1, hap⟩ := Finset.mem_Ico.mp ha
  refine ⟨a, ha1, hap, ?_⟩
  intro v hv hregular
  have hres : v ⌈/⌉ w < (a * v) % p := by
    by_contra! h
    exact hgood (Finset.mem_biUnion.mpr
      ⟨v, Finset.mem_filter.mpr ⟨hv, hregular⟩, Finset.mem_filter.mpr ⟨ha, h⟩⟩)
  have hscale : v ≤ w * (v ⌈/⌉ w) := (ceilDiv_le_iff_le_mul hw).mp le_rfl
  calc
    w + v ≤ w + w * (v ⌈/⌉ w) := Nat.add_le_add_left hscale w
    _ = (v ⌈/⌉ w + 1) * w := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, Nat.add_comm]
    _ ≤ ((a * v) % p) * w := Nat.mul_le_mul_right w hres

#print axioms exists_prime_anchor

end Conjectures.Runner
