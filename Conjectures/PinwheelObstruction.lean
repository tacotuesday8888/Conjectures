module

public import Conjectures.Pinwheel
public import Mathlib.Data.Int.Interval

/-! A nine-task obstruction to bounding the potential after a fold. The density
of this instance exceeds 13/15, outside the scope of Kawamura's conjecture. -/

@[expose] public section

namespace Conjectures.Pinwheel

def obstructionPeriods : Fin 9 → ℕ := ![7, 9, 9, 10, 10, 10, 10, 10, 10]

/-- The potential omits the largest period, using the published sorted order. -/
def potential {n : ℕ} (p : Fin (n + 1) → ℕ) : ℚ :=
  ∑ i : Fin n, 1 / (p i.castSucc : ℚ)

theorem obstruction_parameters :
    Monotone obstructionPeriods ∧ (∀ i, 5 ≤ obstructionPeriods i) ∧
    potential obstructionPeriods = 109 / 126 ∧
    potential obstructionPeriods < 13 / 15 ∧ density obstructionPeriods = 304 / 315 ∧
    13 / 15 < density obstructionPeriods := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [potential, density, Fin.sum_univ_succ, obstructionPeriods, Fin.castSucc]

private abbrev DaySet (p : ℤ → Prop) [DecidablePred p] (l u : ℤ) :=
  (Finset.Ico l u).filter p

private abbrev IsB (s : ℤ → Fin 9) (x : ℤ) := (s x).val = 1 ∨ (s x).val = 2
private abbrev Light (s : ℤ → Fin 9) (x : ℤ) := (s x).val < 3

private lemma add_days (p : ℤ → Prop) [DecidablePred p] {l m u : ℤ}
    (hl : l ≤ m) (hu : m ≤ u) :
    (DaySet p l u).card = (DaySet p l m).card + (DaySet p m u).card := by
  have union : DaySet p l u = DaySet p l m ∪ DaySet p m u := by
    ext x
    simp only [DaySet, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    by_cases h : p x <;> simp [h]
    omega
  rw [union, Finset.card_union_of_disjoint]
  exact (Finset.Ico_disjoint_Ico_consecutive l m u).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma three_light {s : ℤ → Fin 9} {l u x y : ℤ}
    (order : l < x ∧ x < y ∧ y < u) (hx : IsB s x) (hy : IsB s y) (hu : s u = 0) :
    3 ≤ (DaySet (Light s) (l + 1) (u + 1)).card := by
  have contained : ({x, y, u} : Finset ℤ) ⊆ DaySet (Light s) (l + 1) (u + 1) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;>
      simp only [DaySet, Finset.mem_filter, Finset.mem_Ico, Light] <;>
      simp_all [IsB] <;> omega
  have n := Finset.card_le_card contained
  simpa [Finset.card_insert_of_notMem, show x ≠ y by omega,
    show x ≠ u by omega, show y ≠ u by omega] using n

private lemma different {s : ℤ → Fin 9} {a b : ℤ}
    (ha : s a = 0) (hb : IsB s b) : a ≠ b := by
  rintro rfl
  simp [IsB, ha] at hb

/-- Between two A days there must be two B days. Otherwise the ten-day window
beginning at the last B before the first A contains five light days. -/
private lemma separate (s : ℤ → Fin 9)
    (twoB : ∀ d : ℤ, ∃ x y : ℤ, d ≤ x ∧ x < y ∧ y < d + 9 ∧ IsB s x ∧ IsB s y)
    (maxFour : ∀ d, (DaySet (Light s) d (d + 10)).card ≤ 4)
    {t u : ℤ} (htu : t < u) (ht : s t = 0) (hu : s u = 0) :
    ∃ x y : ℤ, t < x ∧ x < y ∧ y < u ∧ IsB s x ∧ IsB s y := by
  let before := DaySet (IsB s) (t - 9) t
  obtain ⟨v, w, hv, hvw, hw, hBv, _⟩ := twoB (t - 9)
  have present : before.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hv, by omega⟩, hBv⟩⟩
  let b := before.max' present
  obtain ⟨bounds, hb⟩ := Finset.mem_filter.mp (before.max'_mem present)
  have bRange : t - 9 ≤ b ∧ b < t := Finset.mem_Ico.mp bounds
  have bIsB : IsB s b := hb
  obtain ⟨x, y, hbx, hxy, hend, hx, hy⟩ := twoB (b + 1)
  have htx : t < x := by
    by_contra! h
    have neq := different ht hx
    have member : x ∈ before := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hx⟩
    have cap : x ≤ b := before.le_max' x member
    omega
  by_cases inside : y < u
  · exact ⟨x, y, htx, hxy, inside, hx, hy⟩
  have setBound : ({b, x, y, t, u} : Finset ℤ) ⊆ DaySet (Light s) b (b + 10) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    have bz : Light s b := by unfold Light; unfold IsB at bIsB; omega
    have xx : Light s x := by unfold Light; unfold IsB at hx; omega
    have yy : Light s y := by unfold Light; unfold IsB at hy; omega
    have tt : Light s t := by simp [Light, ht]
    have uu : Light s u := by simp [Light, hu]
    simp only [DaySet, Finset.mem_filter, Finset.mem_Ico]
    rcases hz with h | h | h | h | h <;> rw [h] <;> exact ⟨⟨by omega, by omega⟩, by assumption⟩
  have five := Finset.card_le_card setBound
  have full := maxFour b
  have cyu : y ≠ u := (different hu hy).symm
  have cxu : x ≠ u := (different hu hx).symm
  simp [Finset.card_insert_of_notMem, show b ≠ x by omega, show b ≠ y by omega,
    show b ≠ t by omega, show b ≠ u by omega, show x ≠ y by omega, show x ≠ t by omega,
    cxu, show y ≠ t by omega, cyu, show t ≠ u by omega] at five
  omega

/-- Every ten A gaps need at least thirty light days in at most seventy days.
The six period-ten tasks leave at most twenty-eight. -/
theorem obstruction_unschedulable : ¬ Schedulable obstructionPeriods := by
  rintro ⟨s, hs⟩
  have twoB (d : ℤ) : ∃ x y : ℤ, d ≤ x ∧ x < y ∧ y < d + 9 ∧ IsB s x ∧ IsB s y := by
    obtain ⟨i, hi⟩ := hs 1 d
    obtain ⟨j, hj⟩ := hs 2 d
    have hi' : i.val < 9 := i.isLt
    have hj' : j.val < 9 := j.isLt
    have ne : i.val ≠ j.val := by
      intro eq
      rw [eq, hj] at hi
      exact (by decide : (2 : Fin 9) ≠ 1) hi
    rcases lt_or_gt_of_ne ne with less | less
    · exact ⟨d + i.val, d + j.val, by omega, by omega, by omega, by simp [IsB, hi], by simp [IsB, hj]⟩
    · exact ⟨d + j.val, d + i.val, by omega, by omega, by omega, by simp [IsB, hj], by simp [IsB, hi]⟩
  have maxFour (d : ℤ) : (DaySet (Light s) d (d + 10)).card ≤ 4 := by
    let C : Finset (Fin 9) := {3, 4, 5, 6, 7, 8}
    have members : C.card = 6 := by decide
    let window := Finset.Ico d (d + 10)
    let heavy := window.filter (fun x => ¬ Light s x)
    have represented : C ⊆ heavy.image s := by
      intro i hi
      have facts : 3 ≤ i.val ∧ obstructionPeriods i = 10 := by
        fin_cases i <;> simp_all [C, obstructionPeriods]
      obtain ⟨off, h⟩ := hs i d
      have bound := off.isLt
      have small : off.val < 10 := lt_of_lt_of_eq bound facts.2
      apply Finset.mem_image.mpr
      refine ⟨d + off.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, h⟩
      simp only [Light, h]
      omega
    have countHeavy := (Finset.card_le_card represented).trans Finset.card_image_le
    have split := Finset.card_filter_add_card_filter_not (s := window) (p := Light s)
    have length : window.card = 10 := by simp [window, Int.card_Ico]
    change C.card ≤ (window.filter (fun x => ¬ Light s x)).card at countHeavy
    change (window.filter (Light s)).card ≤ 4
    omega
  obtain ⟨initial, atStart⟩ := hs 0 0
  let start : ℤ := initial.val
  have initA : s start = 0 := by simpa [start] using atStart
  have lower (k : ℕ) : ∃ t : ℤ, start ≤ t ∧ t ≤ start + 7 * k ∧ s t = 0 ∧
      3 * k ≤ (DaySet (Light s) (start + 1) (t + 1)).card := by
    induction k with
    | zero => exact ⟨start, by omega, by simp, initA, by simp⟩
    | succ k ih =>
      obtain ⟨t, hst, htBound, ht, past⟩ := ih
      obtain ⟨off, nextA⟩ := hs 0 (t + 1)
      have small : off.val < 7 := off.isLt
      let u : ℤ := t + 1 + off.val
      have tu : t < u := by dsimp [u]; omega
      obtain ⟨x, y, hx, hxy, hy, hBx, hBy⟩ := separate s twoB maxFour tu ht nextA
      have gained := three_light ⟨hx, hxy, hy⟩ hBx hBy nextA
      have total := add_days (Light s) (l := start+1) (m := t+1) (u := u+1) (by omega) (by omega)
      refine ⟨u, by omega, by dsimp [u]; omega, nextA, ?_⟩
      omega
  have upper (k : ℕ) : (DaySet (Light s) (start + 1) (start + 1 + 10 * k)).card ≤ 4 * k := by
    induction k with
    | zero => simp [DaySet]
    | succ k ih =>
      have next := maxFour (start + 1 + 10 * k)
      have total := add_days (Light s) (l := start+1) (m := start+1+10*k)
        (u := start+1+10*k+10) (by omega) (by omega)
      have endpoint : start + 1 + 10 * (↑(k + 1) : ℤ) = start + 1 + 10*k + 10 := by omega
      rw [endpoint]
      omega
  obtain ⟨t, _, ht, _, many⟩ := lower 10
  have subset : DaySet (Light s) (start+1) (t+1) ⊆ DaySet (Light s) (start+1) (start+1+10*7) := by
    exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl (by omega))
  have limited := upper 7
  have count := Finset.card_le_card subset
  norm_num at many limited count ht ⊢
  omega

#print axioms obstruction_parameters
#print axioms obstruction_unschedulable

end Conjectures.Pinwheel
