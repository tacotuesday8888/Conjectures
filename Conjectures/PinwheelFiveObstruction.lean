module

public import Conjectures.Pinwheel
public import Mathlib.Data.Int.Interval

/-! The exact-five, nine-task test for the proposed first-eight density criterion.
A schedule would give a 132-day word with five letters and the window counts below. -/

@[expose] public section
namespace Conjectures.Pinwheel
namespace FiveObstruction

def periods : Fin 9 → ℕ := ![5, 8, 10, 11, 11, 11, 11, 13, 13]

def jobClass : Fin 9 → Fin 5 := ![0, 1, 2, 3, 3, 3, 3, 4, 4]

def windows : Fin 5 → ℕ := ![5, 8, 10, 11, 13]

def multiplicity : Fin 5 → ℕ := ![1, 1, 1, 4, 2]

theorem parameters :
    Monotone periods ∧ periods 0 = 5 ∧
    (∑ i : Fin 8, 1 / (periods i.castSucc : ℚ)) = 4951 / 5720 ∧
    (4951 / 5720 : ℚ) < 13 / 15 ∧ density periods = 5391 / 5720 ∧
    (13 / 15 : ℚ) < 5391 / 5720 := by
  refine ⟨by decide, rfl, ?_, by norm_num, ?_, by norm_num⟩ <;>
    norm_num [density, periods, Fin.sum_univ_succ]

/-- In a word of N days, every complete window for a class has the required number of copies.
The function is total, but is sampled only at days strictly below N. -/
def Fits (N : ℕ) (word : ℕ → Fin 5) : Prop :=
  ∀ (c : Fin 5) (d : ℕ), d + windows c ≤ N →
    multiplicity c ≤ ((Finset.range (windows c)).filter fun j => word (d + j) = c).card

/-- A perpetual labeled schedule supplies a finite class word at every horizon. -/
theorem finite_window_necessity (N : ℕ) (sched : Schedulable periods) :
    ∃ word, Fits N word := by
  obtain ⟨s, hs⟩ := sched
  refine ⟨fun d => jobClass (s (d : ℤ)), ?_⟩
  intro c d _
  let jobs := Finset.univ.filter fun i => jobClass i = c
  let hits := (Finset.range (windows c)).filter fun j => jobClass (s ((d + j : ℕ) : ℤ)) = c
  have sizes : ∀ c : Fin 5,
      (Finset.univ.filter (fun i => jobClass i = c)).card = multiplicity c := by decide
  have hperiod : ∀ i : Fin 9, periods i = windows (jobClass i) := by decide
  have sub : jobs ⊆ hits.image (fun j => s ((d + j : ℕ) : ℤ)) := by
    intro i hi
    have hclass := (Finset.mem_filter.mp hi).2
    obtain ⟨off, h⟩ := hs i (d : ℤ)
    have hidx : off.val < windows c := off.isLt.trans_le (le_of_eq ((hperiod i).trans (congrArg windows hclass)))
    have hv : s ((d + off.val : ℕ) : ℤ) = i := by simpa using h
    exact Finset.mem_image.mpr ⟨off.val, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hidx, by rwa [hv]⟩, hv⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa only [jobs, sizes, hits] using bound

/-- Four bits per age, starting with the newest occurrence in each class. -/
def age (s k : ℕ) : ℕ := (s >>> (4 * k)) % 16

def firstSlot (c : ℕ) : ℕ :=
  if c = 0 then 0 else if c = 1 then 1 else if c = 2 then 2 else if c = 3 then 3 else 7

def slotClass (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 2 else if k < 7 then 3 else 4

def nextAge (s chosen k : ℕ) : ℕ :=
  if chosen = slotClass k then
    if k = firstSlot chosen then 0 else age s (k - 1) + 1
  else age s k + 1

def live (s chosen : ℕ) : Bool :=
  nextAge s chosen 0 < 5 && nextAge s chosen 1 < 8 && nextAge s chosen 2 < 10 &&
  nextAge s chosen 6 < 11 && nextAge s chosen 8 < 13

/-- Check that every admissible next class leads to a smaller table index
whose nine ages are at most the transition ages. -/
def rowOK (stateAt : ℕ → ℕ) (destAt : ℕ → ℕ → ℕ) (i : ℕ) : Bool :=
  (List.range 5).all fun c =>
    !live (stateAt i) c || (decide (destAt i c < i) &&
      (List.range 9).all fun k =>
        decide (age (stateAt (destAt i c)) k ≤ nextAge (stateAt i) c k))

private def past (w : ℤ → Fin 5) (c : Fin 5) (t : ℤ) (h : ℕ) : ℕ :=
  ((Finset.Ioc (t - h) t).filter fun x => w x = c).card

private lemma past_succ (w : ℤ → Fin 5) (c : Fin 5) (t : ℤ) (h : ℕ) :
    past w c (t + 1) (h + 1) = past w c t h + (if w (t+1) = c then 1 else 0) := by
  have split : Finset.Ioc (t + 1 - (↑(h + 1) : ℤ)) (t + 1) =
      insert (t + 1) (Finset.Ioc (t - ↑h) t) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  unfold past
  rw [split, Finset.filter_insert]
  have fresh : t + 1 ∉ (Finset.Ioc (t - (h : ℤ)) t).filter (fun x => w x = c) := by
    simp
  by_cases hh : w (t+1) = c <;> simp [hh, fresh]

private lemma enough_past (s : ℤ → Fin 9)
    (hs : ∀ i d, ∃ off : Fin (periods i), s (d + (off.val : ℤ)) = i)
    (c : Fin 5) (t : ℤ) : multiplicity c ≤ past (fun d => jobClass (s d)) c t (windows c) := by
  let jobs := Finset.univ.filter fun i => jobClass i = c
  let hits := (Finset.Ioc (t - (windows c : ℤ)) t).filter fun d => jobClass (s d) = c
  have sizes : ∀ c : Fin 5, (Finset.univ.filter (fun i => jobClass i = c)).card = multiplicity c :=
    by decide
  have hperiod : ∀ i : Fin 9, periods i = windows (jobClass i) := by decide
  have sub : jobs ⊆ hits.image s := by
    intro i hi
    have hc := (Finset.mem_filter.mp hi).2
    obtain ⟨off, h⟩ := hs i (t - windows c + 1)
    have hn : off.val < windows c := off.isLt.trans_le
      (le_of_eq ((hperiod i).trans (congrArg windows hc)))
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by rwa [h]⟩, h⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa only [jobs, sizes, hits, past] using bound

/-- If a window in the actual word has j+1 occurrences of a class, its abstract
age in slot j is less than the window length. Zero initial ages are optimistic. -/
private def Consistent (w : ℤ → Fin 5) (t : ℤ) (A : ℕ → ℕ) : Prop :=
  ∀ (c : Fin 5) (j h : ℕ), j < multiplicity c → j < past w c t h →
    A (firstSlot c + j) < h

private lemma slot_shape (c : Fin 5) {j : ℕ} (hj : j < multiplicity c) :
    slotClass (firstSlot c + j) = c.val ∧ firstSlot c + j < 9 := by
  have spec : ∀ (c : Fin 5) (i : Fin 4), i.val < multiplicity c →
      slotClass (firstSlot c + i.val) = c.val ∧ firstSlot c + i.val < 9 := by decide
  have small : ∀ c : Fin 5, multiplicity c ≤ 4 := by decide
  exact spec c ⟨j, hj.trans_le (small c)⟩ hj

private lemma consistent_next {w : ℤ → Fin 5} {t : ℤ} {s : ℕ}
    (ok : Consistent w t (age s)) :
    Consistent w (t + 1) (nextAge s (w (t+1)).val) := by
  intro c j h hj hh
  cases h with
  | zero => simp [past] at hh
  | succ h =>
    rw [past_succ] at hh
    unfold nextAge
    rw [(slot_shape c hj).1]
    by_cases hhit : w (t+1) = c
    · simp only [hhit, ↓reduceIte] at *
      cases j with
      | zero => simp
      | succ j =>
        have prev := ok c j h (by omega) (by omega)
        have hidx : firstSlot c + (j+1) - 1 = firstSlot c + j := by omega
        simpa only [show firstSlot c + (j + 1) ≠ firstSlot c by omega, ↓reduceIte, hidx]
          using Nat.succ_lt_succ prev
    · have hne : (w (t+1)).val ≠ c.val := fun h => hhit (Fin.ext h)
      simp only [hhit, hne, ↓reduceIte, Nat.add_zero] at *
      exact Nat.succ_lt_succ (ok c j h hj hh)

/-- A table ordered by increasing possible lifetime is a certificate of impossibility:
an actual next day would always force a strictly smaller row number. -/
theorem unschedulable_of_table (stateAt : ℕ → ℕ) (destAt : ℕ → ℕ → ℕ)
    (size seed : ℕ) (inside : seed < size) (initial : stateAt seed = 0)
    (rows : ∀ i < size, rowOK stateAt destAt i = true) : ¬Schedulable periods := by
  rintro ⟨schedule, hs⟩
  let w : ℤ → Fin 5 := fun t => jobClass (schedule t)
  have impossible (i : ℕ) :
      i < size → ∀ t : ℤ, ¬Consistent w t (age (stateAt i)) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi t ok
      let chosen := w (t+1)
      have after : Consistent w (t+1) (nextAge (stateAt i) chosen.val) := consistent_next ok
      have caps (c : Fin 5) :
          nextAge (stateAt i) chosen.val (firstSlot c + (multiplicity c - 1)) < windows c := by
        have pos : ∀ c : Fin 5, 0 < multiplicity c := by decide
        have count := enough_past schedule hs c (t+1)
        apply after c (multiplicity c - 1) (windows c) (by have := pos c; omega)
        change multiplicity c - 1 < past (fun t => jobClass (schedule t)) c (t+1) (windows c)
        have := pos c
        omega
      have runs : live (stateAt i) chosen.val = true := by
        simp only [live, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨caps 0, caps 1⟩, caps 2⟩, caps 3⟩, caps 4⟩
      have checked := List.all_eq_true.mp (rows i hi) chosen.val (List.mem_range.mpr chosen.isLt)
      simp only [runs, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨lt, agree⟩ := checked
      apply ih _ lt (lt.trans hi) (t+1)
      intro c j h hj hh
      have idx := (slot_shape c hj).2
      have eq := List.all_eq_true.mp agree _ (List.mem_range.mpr idx)
      exact (of_decide_eq_true eq).trans_lt (after c j h hj hh)
  apply impossible seed inside 0
  intro c j h _ hh
  rw [initial]
  cases h with
  | zero => simp [past] at hh
  | succ h => simp [age]

#print axioms unschedulable_of_table
#print axioms finite_window_necessity
#print axioms parameters

end FiveObstruction
end Conjectures.Pinwheel
