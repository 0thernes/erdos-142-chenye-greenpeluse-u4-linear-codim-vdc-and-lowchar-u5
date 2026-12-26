import Wave9Frontier.Core
import Wave9Frontier.ChenYeOrder4LinearRank
import Wave9Frontier.GreenPeluseU4AndLowCharU5
import Wave9Frontier.LengMilicevicLinearCodimAndBSG
import Wave9Frontier.FanLottVanDerCorputSquares
import Wave9Frontier.DflowAndSpectralDualityCrowns

/-!
# Wave9Frontier

Root umbrella module for the Wave-9 Erdős #142 Sovereign Zero-Mathlib Lean 4.36.0
Frontier Suite, uniting five zero-overlap pillars:
1. `Wave9Frontier.ChenYeOrder4LinearRank`: All-prime subspace dichotomy, exact orthogonal
   complement identity `|U| · |U^⊥| = p^n`, zero-complex all-order bias identity,
   all-order dense multilinear variety & Lovett `arank ≤ prk` bounds, diagonal & Kronecker
   order-4 separations (`prk = 1`, `srank ≥ r`), differential Schur conservation, and
   Chen–Ye (`arXiv:2611.30721`) linear reverse-rank closure (`REDUCTION_ONLY`).
2. `Wave9Frontier.GreenPeluseU4AndLowCharU5`: Grassmannian subspace intersection,
   integer Gowers `U^2/U^3/U^4` nonnegativity & derivative cascade over any `FinAbGroup`,
   all-prime (`p ≥ 5`) cubic polarization & degree-3 integration, Green–Peluse
   (`arXiv:2612.13906`) `U^4` inverse reduction (`REDUCTION_ONLY`), plus UNCONDITIONAL
   all-`k`/all-`n` low-characteristic `F_2^n` bit-derivative law, Hamming phase tower,
   repeated-direction torsion refutation (`hexagon:2612.03159v2`), pure-kernel exhaustive
   `QS2` classical correlation ceilings on `F_2^3` and `F_2^4` (all 32,768 cubics), and
   all-`n` exponential linear-correlation decay `|E|^2 ≤ (7/8)^n`.
3. `Wave9Frontier.LengMilicevicLinearCodimAndBSG`: All-`m` higher additive energy /
   sumset duality, popular-sum energy capture & tightly controlled energy core flattening
   (`arXiv:2612.23514`), odd-group 3-AP convolution & all-`m` moment bound, and linear
   vs. quadratic codimension strict dominance (`O(r)` vs `O(r^2)`).
4. `Wave9Frontier.FanLottVanDerCorputSquares`: Zero-real van der Corput–Sárközy PSD
   duality, all-prime Paley SRG matrix identity `(2 A_p + I)^2 = p I + (p - 1) J` and
   exact `|S|^2 ≤ p`, EXACT zero-gap square plateau closure `γ_vdC(1) = 1/2` and
   `γ_vdC(2) = γ_vdC(3) = γ_vdC(4) = 1/√5` via global `QS5` SOS factorization + single-point
   QNR dual, all-Paley-prime dual lower bound `γ_vdC(p - 1) ≥ 1/√p`, sharp plateau break
   at `M = 5` (`γ_vdC(5) ≤ 1/3 < 1/√5`), and minimal Euler-brick 4-clique (`γ_vdC(697) ≤ 1/4`).
5. `Wave9Frontier.DflowAndSpectralDualityCrowns`: Universal zero-Mathlib Collatz–Wielandt
   Perron operator engine, subadditive transfer-operator coupling budgets, exact D-flow
   period/scale sandwich, unconditional all-prime orbit direction-sparsity transfer theorem,
   and constructive cleared-integer alteration retention gate.

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
-/
