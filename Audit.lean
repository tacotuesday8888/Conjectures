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
