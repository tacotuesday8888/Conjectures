module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Tactic.NormNum

/-!
# Graffiti.pc Conjecture 253

The counterexample is a connected graph with girth five. Two initial lemmas
record the restriction on high-degree vertices that guided the search.
-/

@[expose] public section

namespace Conjectures.Graffiti253

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every vertex, including each member of the set, must have a neighbor in it. -/
def TotallyDominates (D : Finset V) : Prop :=
  ∀ u, ∃ d ∈ D, G.Adj u d

/-- The number of vertices of degree `k`. -/
def frequency (k : ℕ) : ℕ := (Finset.univ.filter (fun u => G.degree u = k)).card

/-- In a tie for highest frequency, the smaller degree is selected. -/
def IsLeastDegreeMode (m : ℕ) : Prop :=
  (∀ k, frequency G k ≤ frequency G m) ∧ (∀ k < m, frequency G k < frequency G m)

/-- The universal inequality over total dominating sets is equivalent to
the inequality for their minimum cardinality whenever such a set exists. -/
def PublishedClaim : Prop :=
  G.Connected → 5 ≤ G.girth →
    ∀ m, IsLeastDegreeMode G m → ∀ D, TotallyDominates G D → m + 1 ≤ D.card

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem noTriangle (hg : 5 ≤ G.egirth) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let w : G.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have hw : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    simp [w, Walk.isPath_def, hyz.ne, hzx.ne, Ne.symm hxy.ne]
  have h := hg.trans hw.egirth_le_length
  change (5 : ℕ∞) ≤ 3 at h
  norm_num at h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem noSquare (hg : 5 ≤ G.egirth) {v a d b : V}
    (hva : G.Adj v a) (had : G.Adj a d) (hdb : G.Adj d b) (hbv : G.Adj b v)
    (hvd : v ≠ d) (hab : a ≠ b) : False := by
  let w : G.Walk v v := .cons hva (.cons had (.cons hdb (.cons hbv .nil)))
  have hw : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    simp [w, Walk.isPath_def, had.ne, hdb.ne, hbv.ne, Ne.symm hva.ne, Ne.symm hvd, hab]
  have h := hg.trans hw.egirth_le_length
  change (5 : ℕ∞) ≤ 4 at h
  norm_num at h

/-- For an outside vertex, distinct neighbors require distinct dominators,
all outside its own neighborhood. This includes graphs with no cycles. -/
theorem outside_degree_add_dominating_neighbors_le (hg : 5 ≤ G.egirth)
    (D : Finset V) (hD : TotallyDominates G D) (v : V) (hv : v ∉ D) :
    G.degree v + (D ∩ G.neighborFinset v).card ≤ D.card := by
  classical
  choose p hpD hpAdj using hD
  have hcard : (G.neighborFinset v).card ≤ (D \ G.neighborFinset v).card := by
    apply Finset.card_le_card_of_injOn p
    · intro u hu
      have hvu := (G.mem_neighborFinset v u).mp hu
      apply Finset.mem_sdiff.mpr
      refine ⟨hpD u, ?_⟩
      intro hm
      exact noTriangle G hg hvu (hpAdj u) ((G.mem_neighborFinset v _).mp hm).symm
    · intro a ha b hb he
      by_contra hab
      have had := hpAdj a
      have hdb : G.Adj (p a) b := he ▸ (hpAdj b).symm
      have hvd : v ≠ p a := fun h => hv (h ▸ hpD a)
      exact noSquare G hg ((G.mem_neighborFinset v a).mp ha) had hdb
        ((G.mem_neighborFinset v b).mp hb).symm hvd hab
  have hsum := Finset.card_sdiff_add_card_inter D (G.neighborFinset v)
  change (G.neighborFinset v).card + _ ≤ _
  omega

/-- Thus each vertex of degree at least the size of a total dominating set
belongs to that set. -/
theorem high_degree_mem (hg : 5 ≤ G.egirth) (D : Finset V) (hD : TotallyDominates G D)
    (v : V) (hdeg : D.card ≤ G.degree v) : v ∈ D := by
  by_contra hv
  obtain ⟨z, hz, hvz⟩ := hD v
  have hp : 0 < (D ∩ G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz, (G.mem_neighborFinset v z).mpr hvz⟩⟩
  have h := outside_degree_add_dominating_neighbors_le G hg D hD v hv
  omega

/-- Bit `j` of row `i` records the edge between vertices `i` and `j`.
The independent Python verifier constructs the same rows from an edge list. -/
def rows : Array Nat := #[
  28866, 491777, 3671560, 29362244, 234881824, 805309584,
  9, 33, 5242898, 278548, 36, 40, 613416961, 1, 268435969,
  2, 413138946, 2, 553648642, 4, 268439812, 536936452,
  536871176, 69640, 335806472, 16, 16781328, 65552, 17907744, 6557728]

def testEdge (i j : Fin 30) : Bool := (rows[i.val]!).testBit j.val

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The 30-vertex simple graph giving the counterexample. -/
def witness : SimpleGraph (Fin 30) where
  Adj i j := testEdge i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel witness.Adj := fun i j => inferInstanceAs (Decidable (testEdge i j = true))

private def core : Finset (Fin 30) := {0, 1, 2, 3, 4, 5}

private theorem core_dominates : TotallyDominates witness core := by
  unfold TotallyDominates
  decide

private theorem connected_witness : witness.Connected := by
  apply (connected_iff_exists_forall_reachable witness).mpr
  refine ⟨0, fun v => ?_⟩
  obtain ⟨d, hd, hdv⟩ := core_dominates v
  have step (i j : Fin 30) (h : witness.Adj i j) : witness.Reachable i j := h.reachable
  have r₁ := step 0 1 (by decide)
  have r₃ := (step 0 6 (by decide)).trans (step 6 3 (by decide))
  have r₂ := r₃.trans (step 3 2 (by decide))
  have r₅ := (step 0 7 (by decide)).trans (step 7 5 (by decide))
  have r₄ := r₅.trans (step 5 4 (by decide))
  suffices h : witness.Reachable 0 d from h.trans hdv.symm.reachable
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl _
  · exact r₁
  · exact r₂
  · exact r₃
  · exact r₄
  · exact r₅

private def common (i j : Fin 30) : Finset (Fin 30) :=
  Finset.univ.filter fun k => witness.Adj i k ∧ witness.Adj j k

/-- Distinct vertices have at most one common neighbor. -/
private theorem common_bound : ∀ i j, i ≠ j → (common i j).card ≤ 1 := by decide

/-- Adjacent vertices have no common neighbor. -/
private theorem adjacent_common : ∀ i j, witness.Adj i j → common i j = ∅ := by decide

private theorem mem_common {i j k : Fin 30} (hik : witness.Adj i k) (hjk : witness.Adj j k) :
    k ∈ common i j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hjk⟩

private theorem girth_lower : 5 ≤ witness.egirth := by
  apply le_egirth.mpr
  intro r w hw
  apply ENat.natCast_le_natCast.mpr
  have hlen := hw.three_le_length
  by_contra! hsmall
  have h01 := w.adj_getVert_succ (i := 0) (by omega)
  have h12 := w.adj_getVert_succ (i := 1) (by omega)
  have h23 := w.adj_getVert_succ (i := 2) (by omega)
  have h0 := w.getVert_zero
  have hc : w.length = 3 ∨ w.length = 4 := by omega
  rcases hc with h | h
  · have hlast : w.getVert 3 = w.getVert 0 :=
      (w.getVert_of_length_le (by omega)).trans h0.symm
    rw [show 2 + 1 = 3 from rfl, hlast] at h23
    have hm := mem_common h01 h12.symm
    rw [adjacent_common _ _ h23.symm] at hm
    exact Finset.notMem_empty _ hm
  · have hlast : w.getVert 4 = w.getVert 0 :=
      (w.getVert_of_length_le (by omega)).trans h0.symm
    have h34 := w.adj_getVert_succ (i := 3) (by omega)
    rw [show 3 + 1 = 4 from rfl, hlast] at h34
    have distinct (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (hne : a ≠ b) :
        w.getVert a ≠ w.getVert b := fun he => hne <| hw.getVert_injOn'
          (show a ≤ w.length - 1 by omega) (show b ≤ w.length - 1 by omega) he
    have hbound := common_bound _ _ (distinct 0 2 (by decide) (by decide) (by decide))
    exact (distinct 1 3 (by decide) (by decide) (by decide)) <|
      Finset.card_le_one_iff.mp hbound (mem_common h01 h12.symm) (mem_common h34.symm h23)

/-- The exhibited pentagon makes the girth exactly five. -/
theorem witness_girth : witness.girth = 5 := by
  let w : witness.Walk 0 0 :=
    .cons (v := 1) (by decide) (.cons (v := 8) (by decide)
      (.cons (v := 20) (by decide) (.cons (v := 12) (by decide) (.cons (by decide) .nil))))
  have hw : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · rw [Walk.isPath_def]
      change [(1 : Fin 30), 8, 20, 12, 0].Nodup
      decide
    · decide
  have hup : witness.egirth ≤ (5 : ℕ) := hw.egirth_le_length
  have h : witness.egirth = 5 := le_antisymm hup girth_lower
  simp [SimpleGraph.girth, h]

/-- Six vertices have degree six, and every other degree is less frequent. -/
theorem witness_unique_mode : frequency witness 6 = 6 ∧
    ∀ k, k ≠ 6 → frequency witness k < frequency witness 6 := by
  have hbounded : ∀ i : Fin 30, witness.degree i ≤ 6 := by decide
  have hsix : frequency witness 6 = 6 := by decide
  have hstrict : ∀ i : Fin 6, frequency witness i.val < frequency witness 6 := by decide
  refine ⟨hsix, fun k hk => ?_⟩
  by_cases h : k < 6
  · exact hstrict ⟨k, h⟩
  · have hzero : (Finset.univ.filter (fun v => witness.degree v = k)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun {v} _ he => by have := hbounded v; omega)
    rw [hsix]
    simp [frequency, hzero]

private theorem mode_six : IsLeastDegreeMode witness 6 := by
  refine ⟨fun k => ?_, fun k hk => witness_unique_mode.2 k (Nat.ne_of_lt hk)⟩
  rcases eq_or_ne k 6 with rfl | h
  · exact le_rfl
  · exact (witness_unique_mode.2 k h).le

/-- The minimum cardinality is exactly six. The general degree lemma forces all
six highest-degree vertices into any candidate of size less than six. -/
theorem witness_total_domination :
    IsLeast {n : ℕ | ∃ D, TotallyDominates witness D ∧ D.card = n} 6 := by
  have hc : core.card = 6 := by decide
  refine ⟨⟨core, core_dominates, hc⟩, ?_⟩
  rintro n ⟨D, hD, rfl⟩
  by_contra! hsmall
  have hcore : ∀ d ∈ core, witness.degree d = 6 := by decide
  have hin : core ⊆ D := by
    intro d hd
    apply high_degree_mem witness girth_lower D hD d
    rw [hcore d hd]
    omega
  have := Finset.card_le_card hin
  omega

/-- This explicit connected graph satisfies the girth hypothesis and has a
six-element totally dominating set, while its smallest modal degree is six. -/
theorem conjecture253_counterexample : ¬ PublishedClaim witness := by
  intro h
  have hfalse := h connected_witness witness_girth.ge 6 mode_six core core_dominates
  have hs : core.card = 6 := by decide
  omega

#print axioms outside_degree_add_dominating_neighbors_le
#print axioms high_degree_mem
#print axioms witness_unique_mode
#print axioms witness_girth
#print axioms witness_total_domination
#print axioms conjecture253_counterexample

end Conjectures.Graffiti253
