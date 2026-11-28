module

import Conjectures
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Enforce the same axiom allowlist as the printed reports below. -/
elab "#check_foundations " id:ident : command => liftCoreM do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in ← collectAxioms name do
    unless allowed.contains ax do
      throwError "{name} depends on unexpected axiom {ax}"

open Conjectures

#print axioms Runner.releaseFamily_first_releases_fail
#check_foundations Runner.releaseFamily_first_releases_fail
#print axioms Runner.releaseFamily_card
#check_foundations Runner.releaseFamily_card
#print axioms Runner.releaseFamily_witness
#check_foundations Runner.releaseFamily_witness
#print axioms Runner.releaseFamily_exact
#check_foundations Runner.releaseFamily_exact
#print axioms Pinwheel.FiveObstruction.parameters
#check_foundations Pinwheel.FiveObstruction.parameters
#print axioms Pinwheel.FiveObstruction.finite_window_necessity
#check_foundations Pinwheel.FiveObstruction.finite_window_necessity
#print axioms Pinwheel.FiveObstruction.unschedulable_of_table
#check_foundations Pinwheel.FiveObstruction.unschedulable_of_table
#print axioms Pinwheel.FiveObstruction.verified
#check_foundations Pinwheel.FiveObstruction.verified
#print axioms Pinwheel.FiveObstruction.unschedulable
#check_foundations Pinwheel.FiveObstruction.unschedulable
#print axioms Pinwheel.obstruction_parameters
#check_foundations Pinwheel.obstruction_parameters
#print axioms Pinwheel.obstruction_unschedulable
#check_foundations Pinwheel.obstruction_unschedulable
#print axioms Pinwheel.Fold.last_fold_identity
#check_foundations Pinwheel.Fold.last_fold_identity
#print axioms Pinwheel.Fold.folded_density_bound
#check_foundations Pinwheel.Fold.folded_density_bound
#print axioms Pinwheel.Fold.preserves_fifth
#check_foundations Pinwheel.Fold.preserves_fifth
#print axioms Pinwheel.Fold.last_fold_bound_reindex
#check_foundations Pinwheel.Fold.last_fold_bound_reindex
#print axioms Pinwheel.Fold.last_fold_bound
#check_foundations Pinwheel.Fold.last_fold_bound
#print axioms Pinwheel.Fold.seven_example_excluded
#check_foundations Pinwheel.Fold.seven_example_excluded
#print axioms Pinwheel.Fold.has_predecessor_iff
#check_foundations Pinwheel.Fold.has_predecessor_iff
#print axioms Pinwheel.Fold.five_example_excluded
#check_foundations Pinwheel.Fold.five_example_excluded
#print axioms Pinwheel.sharpness_family
#check_foundations Pinwheel.sharpness_family
#print axioms Runner.prime_family
#check_foundations Runner.prime_family
#print axioms Runner.nineteen_witness
#check_foundations Runner.nineteen_witness
#print axioms Pinwheel.at_most_six_tasks
#check_foundations Pinwheel.at_most_six_tasks
#print axioms Pinwheel.reduce_when_others_at_least_47
#check_foundations Pinwheel.reduce_when_others_at_least_47
#print axioms Pinwheel.six_tasks
#check_foundations Pinwheel.six_tasks
#print axioms Graffiti253.outside_degree_add_dominating_neighbors_le
#check_foundations Graffiti253.outside_degree_add_dominating_neighbors_le
#print axioms Graffiti253.high_degree_mem
#check_foundations Graffiti253.high_degree_mem
#print axioms Graffiti253.witness_unique_mode
#check_foundations Graffiti253.witness_unique_mode
#print axioms Graffiti253.witness_girth
#check_foundations Graffiti253.witness_girth
#print axioms Graffiti253.witness_total_domination
#check_foundations Graffiti253.witness_total_domination
#print axioms Graffiti253.conjecture253_counterexample
#check_foundations Graffiti253.conjecture253_counterexample
