import Solution

/-!
# VerifyAxioms — Machine-Checked Kernel Axiom Audit

Prints the exact axiom footprint of all 15 Palomar targets plus key underlying
pillar theorems and control theorems. Every theorem MUST lie strictly within
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

#print axioms Wave9Frontier.Solution.solve_Target01
#print axioms Wave9Frontier.Solution.solve_Target02
#print axioms Wave9Frontier.Solution.solve_Target03
#print axioms Wave9Frontier.Solution.solve_Target04
#print axioms Wave9Frontier.Solution.solve_Target05
#print axioms Wave9Frontier.Solution.solve_Target06
#print axioms Wave9Frontier.Solution.solve_Target07
#print axioms Wave9Frontier.Solution.solve_Target08
#print axioms Wave9Frontier.Solution.solve_Target09
#print axioms Wave9Frontier.Solution.solve_Target10
#print axioms Wave9Frontier.Solution.solve_Target11
#print axioms Wave9Frontier.Solution.solve_Target12
#print axioms Wave9Frontier.Solution.solve_Target13
#print axioms Wave9Frontier.Solution.solve_Target14
#print axioms Wave9Frontier.Solution.solve_Target15

#print axioms Wave9Frontier.ChenYe.lovett_slice_tower_arank_le_rank
#print axioms Wave9Frontier.ChenYe.nonzero_vec_count
#print axioms Wave9Frontier.ChenYe.chenye_linear_step_necessary
#print axioms Wave9Frontier.GreenPeluse.nonclassical_u4_u5_repeated_dir_refutation
#print axioms Wave9Frontier.GreenPeluse.classical_repeated_dir_vanishes
#print axioms Wave9Frontier.GreenPeluse.twoCorrNormSq_dim4_eq_profile
#print axioms Wave9Frontier.GreenPeluse.green_peluse_u4_poly_inverse_reduction
#print axioms Wave9Frontier.LengMilicevic.leng_milicevic_linear_codim_reduction
#print axioms Wave9Frontier.FanLott.vdc_psd_duality_exact
#print axioms Wave9Frontier.FanLott.paley5_sqfree_card_le_two
#print axioms Wave9Frontier.FanLott.vdcP2_global_sos_nonneg
#print axioms Wave9Frontier.DflowSpectral.transfer_operator_sum_budget
