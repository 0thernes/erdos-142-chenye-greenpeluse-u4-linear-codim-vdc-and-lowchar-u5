# Statement Fidelity Ledger

This document verifies 1-to-1 correspondence between mathematical statements in `paper/main.pdf` and formal Lean 4.36.0 types in `Challenge.lean` / `Wave9Frontier/*.lean`.

| Paper Theorem | Formal Lean Identifier | Exact Domain & Statement Fidelity |
| :--- | :--- | :--- |
| Theorem 3.1 (a)–(b) | `linear_functional_kernel_dichotomy`, `subspace_perp_card_mul` | Exact for all `IsPrimeNat p`, all `n : Nat`, all `Subspace p n`. |
| Theorem 3.2 (a)–(c) | `zero_count_bias_identity`, `multilinear_variety_density_lower`, `lovett_slice_tower_arank_le_rank` | Exact for all `IsPrimeNat p`, all orders `d + 1` / `d + 2`, all `n, r : Nat`. |
| Theorem 3.3 | `kronecker_order4_prk_le_one`, `kronecker_order4_srank_ge_r`, `order4_f2_diagonal_exact_bias` | Exact for all `IsPrimeNat p`, all `r : Nat`; exact `7^5 = 16807 > 32768/2`. |
| Theorem 4.1 (a)–(b) | `gowersU2Int_eq_sum_sq_autocorr`, `gowersU4Int_nonneg`, `cubic_integration_all_primes_ge_five` | Exact for all `FinAbGroup N`, all `f : Fin N → Int`, and all `IsPrimeNat p` with `5 ≤ p`. |
| Theorem 4.2 (a)–(c) | `f2_bit_iterated_deriv_exact`, `nonclassical_hamming_tower_order_s`, `classical_repeated_dir_vanishes`, `nonclassical_u4_u5_repeated_dir_refutation` | Exact for all `k ≥ 1`, all `s ≥ 2`, all `n ≥ 1`. |
| Theorem 4.3 (a)–(c) | `twoCorrNormSq_dim4_eq_profile`, `f2_dim3_classical_quad_ceiling`, `f2_dim4_classical_cubic_ceiling_all_32768`, `f2_all_n_linear_correlation_decay` | Exact `QS2` algebraic identities & pure-kernel `decide` covering all 128 quadratics on $\mathbb{F}_2^3$, all 350 parity-admissible weight profiles (all $32{,}768$ cubics) on $\mathbb{F}_2^4$, and all `n : Nat` linear characters. |
| Theorem 5.1 (a)–(d) | `higher_energy_sumset_duality_all_m`, `tightly_controlled_energy_core_capture`, `threeAP_higher_energy_moment_bound`, `odd_zmod_doubling_injective`, `linear_beats_quadratic_codim` | Exact for all `FinAbGroup N`, all odd `N`, all `m ≥ 1`. |
| Theorem 6.1 (a)–(b) | `paley_srg_matrix_square_identity`, `paley_sqfree_card_sq_le_p`, `paleyChar5`, `paley5_sqfree_card_le_two` | Exact for every `PaleyCharacter p`, instantiated constructively at `p = 5`. |
| Theorem 6.2 (a)–(e) | `vdc_M1_exact_closure`, `vdcP2_normalization`, `vdcP2_global_sos_nonneg`, `vdc_plateau_M2_M3_M4_dual_lower`, `vdc_all_paley_prime_dual_lower`, `vdc_plateau_break_M5_pythagorean`, `vdc_euler_brick_4clique_M697` | Exact global polynomial SOS in `QS5` (zero floating point), exact single-point dual at $\theta = 2/5$, exact all-Paley-prime dual in `QuadInt p`, exact integer square cliques at $M = 5$ and $M = 697$. |
| Theorem 7.1 (a)–(c) | `collatz_wielandt_total_mass_sandwich`, `transfer_operator_sum_budget`, `prime_orbit_direction_sparsity_transfer`, `alteration_retention_gate_exact`, `dflow_scale_overhead_monotone` | Exact for all dimensions `m`, steps `n`, primes `IsPrimeNat p`, witness lists `W`. |
