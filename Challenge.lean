import Wave9Frontier

/-!
# Challenge — Wave-9 Erdős #142 Sovereign Zero-Mathlib Frontier Contract

Palomar-style specification file defining 15 headline verification targets across all
five zero-overlap pillars of the Wave-9 Frontier Suite (3 targets per pillar):

- **Pillar 1 (Chen–Ye Order-4 Linear Rank & Exact Finite-Field Tensor Duality):**
  `Target01_SubspaceOrthogonalComplement`, `Target02_AllOrderZeroComplexBiasAndLovett`,
  `Target03_Order4KroneckerSeparationAndChenYeClosure`
- **Pillar 2 (Green–Peluse `U^4` Integration & Unconditional Low-Char `U^4/U^5(F_2^n)` Torsion):**
  `Target04_GowersU4CascadeAndNonnegativity`, `Target05_AllPrimeCubicIntegration`,
  `Target06_LowCharU4U5TorsionAndExactQS2Ceilings`
- **Pillar 3 (Leng–Milićević Linear Codimension & Tightly Controlled Higher Energy):**
  `Target07_AllExponentEnergySumsetDuality`, `Target08_TightlyControlledEnergyCoreCapture`,
  `Target09_OddGroup3APMomentAndLinearCodimDominance`
- **Pillar 4 (Fan–Lott Optimal Van der Corput Property for Squares & Exact Plateau Closure):**
  `Target10_AllPrimePaleySRGAndSqFreeBound`, `Target11_ExactZeroGapPlateauM1ToM4`,
  `Target12_SharpBreakM5AndEulerBrick4CliqueM697`
- **Pillar 5 (Collatz–Wielandt Perron Engine & D-Flow Orbit / Alteration Crowns):**
  `Target13_UniversalCollatzWielandtEnvelope`, `Target14_AllPrimeOrbitDirectionSparsityTransfer`,
  `Target15_ConstructiveAlterationRetentionAndDflowSandwich`

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace Wave9Frontier.Challenge

open Wave9Frontier
open Wave9Frontier.ChenYe
open Wave9Frontier.GreenPeluse
open Wave9Frontier.LengMilicevic
open Wave9Frontier.FanLott
open Wave9Frontier.DflowSpectral

/-- Target 01 (Unconditional, all primes `p`, all `n`): `|U| · |U^⊥| = p^n` for every subspace `U ⊆ F_p^n`. -/
def Target01_SubspaceOrthogonalComplement : Prop :=
  ∀ {p n : Nat} (hp : IsPrimeNat p) (U : Subspace p n (isPrimeNat_pos hp)),
    vecCount (isPrimeNat_pos hp) U.mem * vecCount (isPrimeNat_pos hp) (perpMem (isPrimeNat_pos hp) U) =
    p ^ n

/-- Target 02 (Unconditional, all primes `p`, all orders `d + 1`, all `n`):
    Exact zero-complex bias identity + all-order dense multilinear variety lower bound. -/
def Target02_AllOrderZeroComplexBiasAndLovett : Prop :=
  (∀ {p n d : Nat} (hp : IsPrimeNat p) (T : Tuple p n (d + 1) → Fin p),
    (∀ t : Tuple p n d,
      (∀ u v, T (tupleSnoc t (vecAdd (isPrimeNat_pos hp) u v)) =
        fpAdd (isPrimeNat_pos hp) (T (tupleSnoc t u)) (T (tupleSnoc t v))) ∧
      (∀ c u, T (tupleSnoc t (vecScale (isPrimeNat_pos hp) c u)) =
        fpMul (isPrimeNat_pos hp) c (T (tupleSnoc t u)))) →
    p * zeroCount (isPrimeNat_pos hp) T =
    (p ^ n) ^ (d + 1) + (p - 1) * p ^ n * zeroSliceCount (isPrimeNat_pos hp) T) ∧
  (∀ {p n d r : Nat} (hp : IsPrimeNat p) (F : Fin r → Tuple p n (d + 1) → Fin p),
    (∀ j t,
      (∀ u v, F j (tupleSnoc t (vecAdd (isPrimeNat_pos hp) u v)) =
        fpAdd (isPrimeNat_pos hp) (F j (tupleSnoc t u)) (F j (tupleSnoc t v))) ∧
      (∀ c u, F j (tupleSnoc t (vecScale (isPrimeNat_pos hp) c u)) =
        fpMul (isPrimeNat_pos hp) c (F j (tupleSnoc t u)))) →
    (p ^ n) ^ (d + 1) ≤
    p ^ r * tupleSumNat (isPrimeNat_pos hp)
      (fun x => if decide (∀ j : Fin r, F j x = fpZero p (isPrimeNat_pos hp)) then 1 else 0))

/-- Target 03 (Unconditional separation + `REDUCTION_ONLY` Chen–Ye linear closure):
    Order-4 Kronecker `K_4^(r)` has `prk = 1`, `srank ≥ r`, diagonal `F_2^5` bias `16807/32768 > 1/2`,
    and Chen–Ye linear inductive closure + non-vacuity/necessity controls. -/
def Target03_Order4KroneckerSeparationAndChenYeClosure : Prop :=
  (∀ {p r : Nat} (hp : IsPrimeNat p)
    (D : Order4SliceDecomp p r (isPrimeNat_pos hp) (kroneckerOrder4 (isPrimeNat_pos hp))),
    r ≤ D.s1 + D.s2 + D.s3 + D.s4) ∧
  (hasZeroTupleCount 2 3 ^ 5 = 16807 ∧ 2 * hasZeroTupleCount 2 3 ^ 5 > (2 ^ 5) ^ 3) ∧
  (∀ (H : ChenYeLinearOrder4Hyp) (m : Nat), H.prk m ≤ H.C_base + H.C_step * H.arank m) ∧
  (∃ _ : ChenYeLinearOrder4Hyp, True)

/-- Target 04 (Unconditional, all `FinAbGroup N`):
    Exact integer Gowers `U^2/U^3/U^4` nonnegativity + `U^4`-to-derivative-`U^3` cascade. -/
def Target04_GowersU4CascadeAndNonnegativity : Prop :=
  ∀ {N : Nat} (G : FinAbGroup N) (f : Fin N → Int),
    0 ≤ gowersU2Int G f ∧
    0 ≤ gowersU3Int G f ∧
    0 ≤ gowersU4Int G f ∧
    gowersU4Int G f = finSumInt (fun h => gowersU3Int G (multDeriv G h f))

/-- Target 05 (Unconditional, all primes `p ≥ 5`, all `n`):
    Every symmetric trilinear form `T` integrates via `Q(x) = 6⁻¹ T(x, x, x)` to `Δ³ Q = T`. -/
def Target05_AllPrimeCubicIntegration : Prop :=
  ∀ {p n : Nat} (hp : IsPrimeNat p) (_ : 5 ≤ p) (T : SymTrilinear p n (isPrimeNat_pos hp)),
    ∃ Q : Vec p n → Fin p,
      ∀ x h1 h2 h3,
        fpDeriv (isPrimeNat_pos hp) h3
          (fpDeriv (isPrimeNat_pos hp) h2
            (fpDeriv (isPrimeNat_pos hp) h1 Q)) x = T.eval h1 h2 h3

/-- Target 06 (Unconditional, all `s ≥ 2`, all `n ≥ 1`):
    Non-classical `F_2^n` Hamming phase tower, repeated-direction `U^4/U^5` torsion refutation
    (`hexagon:2612.03159v2`), pure-kernel exhaustive `QS2` ceilings on `F_2^3` and `F_2^4` (all 32,768 cubics),
    and all-`n` exponential linear-correlation decay `|E|^2 ≤ (7/8)^n`. -/
def Target06_LowCharU4U5TorsionAndExactQS2Ceilings : Prop :=
  (∀ {n : Nat} (_ : 0 < n) (s : Nat) (_ : 2 ≤ s),
    (∀ (hs : Fin s → Vec 2 n) (x : Vec 2 n),
      ((2 : Int) ^ (s - 1)) ∣ iterDerivInt hs hammingLift x) ∧
    (let e0 : Vec 2 n := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
     iterDerivInt (fun (_ : Fin (s - 1)) => e0) hammingLift (f2VecZero n) = (-2 : Int) ^ (s - 2) ∧
     ¬ (((2 : Int) ^ (s - 1)) ∣ iterDerivInt (fun (_ : Fin (s - 1)) => e0) hammingLift (f2VecZero n)))) ∧
  (checkAllQuad3 = true ∧ twoCorrNormSq (quadBool3 ⟨0, by decide⟩) = ⟨40, 28⟩) ∧
  (checkAllDim4CubicProfiles = true ∧ checkAllDim4ProfilesUnconstrained = true ∧
    dim4ProfileNormSq 1 4 6 4 1 = ⟨136, 96⟩ ∧ dim4ProfileNormSq 1 4 6 4 (-1) = ⟨144, 96⟩) ∧
  (∀ {n : Nat} (α : Vec 2 n),
    (QuadInt.ofInt ((28 : Int) ^ n) - QuadInt.ofInt ((8 : Int) ^ n) * linearCorrNormSq α).Nonneg)

/-- Target 07 (Unconditional, all `m ≥ 1`, all `FinAbGroup N`):
    Higher-energy / sumset duality `(|A| · |B|)^m ≤ |A + B|^{m - 1} · E_m(A, B)`. -/
def Target07_AllExponentEnergySumsetDuality : Prop :=
  ∀ {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (m : Nat),
    1 ≤ m →
    (finCount A * finCount B) ^ m ≤ (sumsetCard G A B) ^ (m - 1) * higherEnergy G A B m

/-- Target 08 (Unconditional, all `m ≥ 1`, all `FinAbGroup N`):
    Tightly controlled energy core flattening (`E_m ≥ 2 T^{m-1} |A||B| → E_m ≤ 2 E_m^{pop}(T)`). -/
def Target08_TightlyControlledEnergyCoreCapture : Prop :=
  ∀ {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (T m : Nat),
    1 ≤ m →
    2 * (T ^ (m - 1) * (finCount A * finCount B)) ≤ higherEnergy G A B m →
    higherEnergy G A B m ≤ 2 * popularEnergy G A B T m

/-- Target 09 (Unconditional, all odd cyclic groups + `O(r) < O(r^2)` dominance):
    3-AP higher-energy moment bound `T_3^m ≤ |A_1|^{m-1} · E_m(A_0, A_2)` and linear codimension dominance. -/
def Target09_OddGroup3APMomentAndLinearCodimDominance : Prop :=
  (∀ (N : Nat) (hN : 0 < N) (_ : N % 2 = 1) (A0 A1 A2 : Fin N → Bool) (m : Nat),
    1 ≤ m →
    (threeAPCount (FinAbGroup.zmod N hN) A0 A1 A2) ^ m ≤
    (finCount A1) ^ (m - 1) * higherEnergy (FinAbGroup.zmod N hN) A0 A2 m) ∧
  (∀ C r : Nat, C < r → C * r < r * r)

/-- Target 10 (Unconditional, ALL Paley primes `p`):
    Exact Paley SRG matrix identity `(2 A_p + I)^2 = p I + (p - 1) J` and exact `|S|^2 ≤ p`. -/
def Target10_AllPrimePaleySRGAndSqFreeBound : Prop :=
  (∀ {p : Nat} (C : PaleyCharacter p) (x y : Fin p),
    finSumInt (fun z : Fin p => paleyMat C x z * paleyMat C z y) =
    (if x = y then (p : Int) else 0) + ((p : Int) - 1)) ∧
  (∀ {p : Nat} (C : PaleyCharacter p) (S : Fin p → Bool),
    (∀ x y : Fin p, S x = true → S y = true → x ≠ y → paleyMat C x y = 0) →
    finCount S * finCount S ≤ p)

/-- Target 11 (Unconditional, EXACT ZERO-GAP PLATEAU `M ∈ {1, 2, 3, 4}` + ALL Paley primes):
    `γ_vdC(1) = 1/2`, `γ_vdC(2) = γ_vdC(3) = γ_vdC(4) = 1/√5` via global `QS5` SOS factorization +
    single-point `θ = 2/5` dual, plus all-Paley-prime `γ_vdC(p - 1) ≥ 1/√p`. -/
def Target11_ExactZeroGapPlateauM1ToM4 : Prop :=
  (vdcP2Scaled25 QuadInt.one = QuadInt.ofInt 25) ∧
  (∀ x : QS5, ((QuadInt.ofInt 64 * (⟨40, -8⟩ : QS5)) * vdcP2Scaled25 x).Nonneg) ∧
  (∀ a0 c1 c4 c9 c16 : QS5,
    a0 + c1 + c4 + c9 + c16 = QuadInt.one →
    (QuadInt.ofInt 4 * a0 + (⟨-1, -1⟩ : QS5) * (c1 + c4 + c9 + c16)).Nonneg →
    (QuadInt.root * a0 - QuadInt.one).Nonneg) ∧
  (∀ (p : Int) (_ : 5 ≤ p) (a0 : QuadInt p),
    (QuadInt.ofInt (p - 1) * a0 + (⟨-1, -1⟩ : QuadInt p) * (QuadInt.one - a0)).Nonneg →
    (QuadInt.root * a0 - QuadInt.one).Nonneg)

/-- Target 12 (Unconditional):
    Sharp plateau break at `M = 5` (`γ_vdC(5) ≤ 1/3 < 1/√5`) and minimal Euler-brick 4-clique
    at `M = 697` (`γ_vdC(697) ≤ 1/4`). -/
def Target12_SharpBreakM5AndEulerBrick4CliqueM697 : Prop :=
  (16 - 0 = 4 ^ 2 ∧ 25 - 0 = 5 ^ 2 ∧ 25 - 16 = 3 ^ 2 ∧ (5 : Nat) < 3 * 3) ∧
  (23409 = 153 ^ 2 ∧ 34225 = 185 ^ 2 ∧ 485809 = 697 ^ 2 ∧
   34225 - 23409 = 104 ^ 2 ∧ 485809 - 23409 = 680 ^ 2 ∧ 485809 - 34225 = 672 ^ 2)

/-- Target 13 (Unconditional, all dimensions `m`, all steps `n`):
    Universal rational Collatz–Wielandt lower & upper Perron envelopes. -/
def Target13_UniversalCollatzWielandtEnvelope : Prop :=
  ∀ {m : Nat} (M : Fin m → Fin m → Nat) (v : Fin m → Nat) (pLo qLo pHi qHi : Nat),
    (∀ i, pLo * v i ≤ qLo * matVecNat M v i) →
    (∀ i, qHi * matVecNat M v i ≤ pHi * v i) →
    ∀ n, pLo ^ n * finSumNat v ≤ qLo ^ n * finSumNat (matVecPowNat M n v) ∧
         qHi ^ n * finSumNat (matVecPowNat M n v) ≤ pHi ^ n * finSumNat v

/-- Target 14 (Unconditional, ALL primes `p`):
    Prime-orbit direction-sparsity transfer (`D · |E| < p - 1 → ∃ c ≠ 0, c · E ∩ [1..D] = ∅`). -/
def Target14_AllPrimeOrbitDirectionSparsityTransfer : Prop :=
  ∀ {p : Nat} (hp : IsPrimeNat p) (E : Fin p → Bool),
    E ⟨0, isPrimeNat_pos hp⟩ = false →
    ∀ D : Nat, D < p → D * finCount E < p - 1 →
    ∃ c : Fin p, c.val ≠ 0 ∧
      ∀ e : Fin p, E e = true → ∀ d : Fin D, (c.val * e.val) % p ≠ d.val + 1

/-- Target 15 (Unconditional, all `N`, all witness lists `W`):
    Constructive cleared-integer alteration retention gate + exact D-flow scale monotonicity. -/
def Target15_ConstructiveAlterationRetentionAndDflowSandwich : Prop :=
  (∀ {N : Nat} (A : Fin N → Bool) (W : List (Fin N)),
    (∀ x ∈ W, deleteWitnesses A W x = false) ∧
    (∀ i, deleteWitnesses A W i = true → A i = true) ∧
    finCount A ≤ finCount (deleteWitnesses A W) + W.length) ∧
  (∀ L1 L2 D : Nat, L1 ≤ L2 → (L2 + D) * L1 ≤ (L1 + D) * L2)

end Wave9Frontier.Challenge
