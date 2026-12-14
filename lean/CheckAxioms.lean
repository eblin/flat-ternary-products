import FlatProducts

open FlatProducts

#print axioms coeff_flat
#print axioms word_ext
#print axioms word_card
#print axioms count_mono
#print axioms count_lower
#print axioms full_trunc
#print axioms B_le_V
#print axioms B_le_F
#print axioms V_le_T
#print axioms F_le_T
#print axioms full_one
#print axioms F_lower
#print axioms B_lower
#print axioms partners_lower
#print axioms minimum_partners
#print axioms truncation
#print axioms growth_of_truncated_estimate
#print axioms nonunique_minimum
#print axioms block_formula
#print axioms radius_pow
#print axioms pack_injective
#print axioms pack_spacing
#print axioms pack_bound
#print axioms pack_eval
#print axioms orthogonality
#print axioms parseval
#print axioms prefix_bound
#print axioms hartley_iso
#print axioms hartley_le
#print axioms conv_split
#print axioms product_bound
#print axioms cube_bound
#print axioms estimate_of_packed
#print axioms volume_count
#print axioms tail_bound
#print axioms packed_estimate
#print axioms truncated_estimate
#print axioms growth_three

-- Enforce the allowlist even for declarations added without a print command.
open Lean in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants do
    if `FlatProducts |>.isPrefixOf name then
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
