# Claims Registry & Verification Tier Classification

Every headline claim in this repository is explicitly mapped to its Lean 4.36.0 symbol,
verification tier, and independent check.

## Tier Legend
- **`UNCONDITIONAL_KERNEL`:** Proved unconditionally from scratch in Lean 4.36.0 (zero Mathlib) using only `[propext, Classical.choice, Quot.sound]`, re-verified via `leanchecker --fresh`.
- **`REDUCTION_ONLY`:** Conditional algebraic closure from explicitly typed analytic hypotheses (Chen–Ye `arXiv:2611.30721`, Green–Peluse `arXiv:2612.13906`, Leng–Milićević `arXiv:2612.23514`), paired with machine-checked non-vacuity and necessity controls.

## Palomar Contract Targets (15/15 Kernel-Verified)

| Target | Theorem Symbol | Tier | Independent Python Oracle |
| :--- | :--- | :--- | :--- |
| Target 01 | `Wave9Frontier.Solution.solve_Target01` (`subspace_perp_card_mul`) | `UNCONDITIONAL_KERNEL` | `verify_pillar1` |
| Target 02 | `Wave9Frontier.Solution.solve_Target02` (`zero_count_bias_identity`, `multilinear_variety_density_lower`) | `UNCONDITIONAL_KERNEL` | `verify_pillar1` |
| Target 03 | `Wave9Frontier.Solution.solve_Target03` (`kronecker_order4_srank_ge_r`, `order4_f2_diagonal_exact_bias`, `chenye_order4_linear_closure_reduction`) | `UNCONDITIONAL_KERNEL` (separations) + `REDUCTION_ONLY` (Chen–Ye closure) | `verify_pillar1` |
| Target 04 | `Wave9Frontier.Solution.solve_Target04` (`gowersU2Int_nonneg` .. `gowersU4_eq_sum_U3_deriv`) | `UNCONDITIONAL_KERNEL` | `verify_pillar2` |
| Target 05 | `Wave9Frontier.Solution.solve_Target05` (`cubic_integration_all_primes_ge_five`) | `UNCONDITIONAL_KERNEL` | `verify_pillar2` |
| Target 06 | `Wave9Frontier.Solution.solve_Target06` (`nonclassical_hamming_tower_order_s`, `f2_dim3_classical_quad_ceiling`, `f2_dim4_classical_cubic_ceiling_all_32768`, `f2_all_n_linear_correlation_decay`) | `UNCONDITIONAL_KERNEL` | `verify_pillar2` |
| Target 07 | `Wave9Frontier.Solution.solve_Target07` (`higher_energy_sumset_duality_all_m`) | `UNCONDITIONAL_KERNEL` | `verify_pillar3` |
| Target 08 | `Wave9Frontier.Solution.solve_Target08` (`tightly_controlled_energy_core_capture`) | `UNCONDITIONAL_KERNEL` | `verify_pillar3` |
| Target 09 | `Wave9Frontier.Solution.solve_Target09` (`threeAP_higher_energy_moment_bound`, `odd_zmod_doubling_injective`, `linear_beats_quadratic_codim`) | `UNCONDITIONAL_KERNEL` | `verify_pillar3` |
| Target 10 | `Wave9Frontier.Solution.solve_Target10` (`paley_srg_matrix_square_identity`, `paley_sqfree_card_sq_le_p`) | `UNCONDITIONAL_KERNEL` | `verify_pillar4` |
| Target 11 | `Wave9Frontier.Solution.solve_Target11` (`vdcP2_global_sos_nonneg`, `vdc_plateau_M2_M3_M4_dual_lower`, `vdc_all_paley_prime_dual_lower`) | `UNCONDITIONAL_KERNEL` | `verify_pillar4` |
| Target 12 | `Wave9Frontier.Solution.solve_Target12` (`vdc_plateau_break_M5_pythagorean`, `vdc_euler_brick_4clique_M697`) | `UNCONDITIONAL_KERNEL` | `verify_pillar4` |
| Target 13 | `Wave9Frontier.Solution.solve_Target13` (`collatz_wielandt_total_mass_sandwich`) | `UNCONDITIONAL_KERNEL` | `verify_pillar5` |
| Target 14 | `Wave9Frontier.Solution.solve_Target14` (`prime_orbit_direction_sparsity_transfer`) | `UNCONDITIONAL_KERNEL` | `verify_pillar5` |
| Target 15 | `Wave9Frontier.Solution.solve_Target15` (`alteration_retention_gate_exact`, `dflow_scale_overhead_monotone`) | `UNCONDITIONAL_KERNEL` | `verify_pillar5` |

## Explicit Non-Claims
- **Does NOT claim a solution to Erdős Problem #142** (\$10,000, open worldwide).
- **Does NOT claim unconditional Lean proofs of the deep analytic external theorems** of Chen–Ye (`arXiv:2611.30721`), Green–Peluse (`arXiv:2612.13906`), Leng–Milićević (`arXiv:2612.23514`), or Fan–Lott's asymptotic upper/lower exponents (`arXiv:2610.07765`).
- **Does NOT claim journal peer review.**
