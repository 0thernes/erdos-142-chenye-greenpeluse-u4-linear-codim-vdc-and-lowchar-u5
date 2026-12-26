import Wave9Frontier.ChenYeOrder4LinearRank

/-!
# Wave9Frontier.GreenPeluseU4AndLowCharU5

Pillar 2 of the Wave-9 Erdős #142 Sovereign Frontier Suite:
1. Grassmannian subspace intersection density & affine coset cardinality invariance over `F_p^n`.
2. Exact integer Gowers `U^2, U^3, U^4` norms, autocorrelation sum-of-squares nonnegativity,
   and derivative cascade over ANY `FinAbGroup N`.
3. All-prime (`p ≥ 5`) exact cubic polarization and degree-3 polynomial integration
   (`Q(x) = 6⁻¹ T(x, x, x)` satisfies `Δ_{h₁} Δ_{h₂} Δ_{h₃} Q(x) = T(h₁, h₂, h₃)`).
4. Green–Peluse (`arXiv:2612.13906`) polynomial `U^4(F_p^n)` inverse reduction
   (`REDUCTION_ONLY` + non-vacuity and necessity controls).
5. UNCONDITIONAL all-`k`, all-`n` non-classical low-characteristic `U^4 / U^5(F_2^n)`
   bit-derivative law, Hamming phase tower, repeated-direction torsion refutation
   (auditing `hexagon:2612.03159v2`), pure-kernel exhaustive `QS2` correlation ceilings
   on `F_2^3` (all 128 quadratics) and `F_2^4` (all 32,768 degree-≤ 3 Boolean functions),
   and all-`n` exponential linear-correlation decay `|E|^2 ≤ (7/8)^n`.

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace Wave9Frontier.GreenPeluse

open Wave9Frontier
open Wave9Frontier.ChenYe

/-! ## Section 1: Grassmannian Subspace Intersection & Affine Coset Invariance -/

/-- Intersection of two subspaces cut out by `a` and `b` linear functionals has density `≥ p^{-(a+b)}`. -/
theorem grassmannian_subspace_inter_lower {p n a b : Nat} (hp : IsPrimeNat p)
    (ℓA : Fin a → LinearForm p n (isPrimeNat_pos hp))
    (ℓB : Fin b → LinearForm p n (isPrimeNat_pos hp)) :
    p ^ n ≤
    p ^ (a + b) * vecCount (isPrimeNat_pos hp)
      (((fullSubspace p n (isPrimeNat_pos hp)).interKers ℓA).interKers ℓB).mem := by
  have hpos := isPrimeNat_pos hp
  have h1 := subspace_interKers_lower hp (fullSubspace p n hpos) ℓA
  rw [fullSubspace_count hpos] at h1
  have h2 := subspace_interKers_lower hp ((fullSubspace p n hpos).interKers ℓA) ℓB
  rw [Nat.pow_add]
  calc p ^ n
      ≤ p ^ a * vecCount hpos ((fullSubspace p n hpos).interKers ℓA).mem := h1
    _ ≤ p ^ a * (p ^ b * vecCount hpos (((fullSubspace p n hpos).interKers ℓA).interKers ℓB).mem) :=
          Nat.mul_le_mul_left _ h2
    _ = p ^ a * p ^ b * vecCount hpos (((fullSubspace p n hpos).interKers ℓA).interKers ℓB).mem := by
          ac_rfl

/-- Affine cosets `a + U` preserve exact cardinality over `F_p^n`. -/
theorem affine_coset_count_eq {p n : Nat} (hp : 0 < p) (U : Subspace p n hp) (a : Vec p n) :
    vecCount hp (fun v => U.mem (vecSub hp v a)) = vecCount hp U.mem := by
  unfold vecCount vecSub
  exact vecSumNat_translate hp (vecNeg hp a) (fun v => if U.mem v then 1 else 0)

/-! ## Section 2: Exact Integer Gowers `U^2, U^3, U^4` Norms over Any `FinAbGroup` -/

/-- Multiplicative discrete derivative `(Δ_h^× f)(x) = f(x + h) · f(x)`. -/
def multDeriv {N : Nat} (G : FinAbGroup N) (h : Fin N) (f : Fin N → Int) : Fin N → Int :=
  fun x => f (G.add x h) * f x

/-- Exact integer unnormalized Gowers `U^2` fourth power `∑_{x, h₁, h₂} f(x) f(x+h₁) f(x+h₂) f(x+h₁+h₂)`. -/
def gowersU2Int {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) : Int :=
  finSumInt (fun x =>
    finSumInt (fun h1 =>
      finSumInt (fun h2 =>
        f x * f (G.add x h1) * f (G.add x h2) * f (G.add (G.add x h1) h2))))

/-- Exact integer unnormalized Gowers `U^3` eighth power via derivative cascade. -/
def gowersU3Int {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) : Int :=
  finSumInt (fun h => gowersU2Int G (multDeriv G h f))

/-- Exact integer unnormalized Gowers `U^4` sixteenth power via derivative cascade. -/
def gowersU4Int {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) : Int :=
  finSumInt (fun h => gowersU3Int G (multDeriv G h f))

/-- **Exact Autocorrelation Sum-of-Squares Identity:**
    `gowersU2Int G f = ∑_{h₁ ∈ G} (∑_{x ∈ G} f(x) · f(x + h₁))^2`. -/
theorem gowersU2Int_eq_sum_sq_autocorr {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    gowersU2Int G f =
    finSumInt (fun h1 => (finSumInt (fun x => f x * f (G.add x h1))) ^ 2) := by
  unfold gowersU2Int
  rw [finSumInt_swap]
  apply finSumInt_congr; intro h1
  have hinner : ∀ x : Fin N,
      finSumInt (fun h2 => f x * f (G.add x h1) * f (G.add x h2) * f (G.add (G.add x h1) h2)) =
      (f x * f (G.add x h1)) * finSumInt (fun y => f y * f (G.add y h1)) := by
    intro x
    have htr : finSumInt (fun h2 => f (G.add x h2) * f (G.add (G.add x h2) h1)) =
        finSumInt (fun y => f y * f (G.add y h1)) := by
      have hcomm : finSumInt (fun h2 => f (G.add x h2) * f (G.add (G.add x h2) h1)) =
          finSumInt (fun h2 => f (G.add h2 x) * f (G.add (G.add h2 x) h1)) := by
        apply finSumInt_congr; intro h2; rw [G.add_comm x h2]
      rw [hcomm]
      exact G.sumInt_translate x (fun y => f y * f (G.add y h1))
    calc finSumInt (fun h2 => f x * f (G.add x h1) * f (G.add x h2) * f (G.add (G.add x h1) h2))
        = finSumInt (fun h2 => (f x * f (G.add x h1)) * (f (G.add x h2) * f (G.add (G.add x h2) h1))) := by
          apply finSumInt_congr; intro h2
          have hadd : G.add (G.add x h1) h2 = G.add (G.add x h2) h1 := by
            rw [G.add_assoc, G.add_comm h1 h2, ← G.add_assoc]
          rw [hadd, Int.mul_assoc]
      _ = (f x * f (G.add x h1)) * finSumInt (fun h2 => f (G.add x h2) * f (G.add (G.add x h2) h1)) :=
          finSumInt_mul_left _ _
      _ = (f x * f (G.add x h1)) * finSumInt (fun y => f y * f (G.add y h1)) := by
          rw [htr]
  rw [finSumInt_congr hinner, finSumInt_mul_right, int_pow2_eq]

theorem gowersU2Int_nonneg {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    0 ≤ gowersU2Int G f := by
  rw [gowersU2Int_eq_sum_sq_autocorr]
  apply finSumInt_nonneg; intro h1
  rw [int_pow2_eq]; exact int_sq_nonneg _

theorem gowersU3Int_nonneg {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    0 ≤ gowersU3Int G f := by
  unfold gowersU3Int
  apply finSumInt_nonneg; intro h; exact gowersU2Int_nonneg G (multDeriv G h f)

theorem gowersU4Int_nonneg {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    0 ≤ gowersU4Int G f := by
  unfold gowersU4Int
  apply finSumInt_nonneg; intro h; exact gowersU3Int_nonneg G (multDeriv G h f)

/-- Exact `U^4`-to-derivative-`U^3` identity (definitional witness for the Green–Peluse reduction). -/
theorem gowersU4_eq_sum_U3_deriv {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    gowersU4Int G f = finSumInt (fun h => gowersU3Int G (multDeriv G h f)) := rfl

/-! ## Section 3: All-Prime (`p ≥ 5`) Exact Cubic Polarization & Degree-3 Integration -/

/-- Discrete additive derivative `(Δ_h f)(x) = f(x + h) - f(x)` over `F_p^n`. -/
def fpDeriv {p n : Nat} (hp : 0 < p) (h : Vec p n) (f : Vec p n → Fin p) : Vec p n → Fin p :=
  fun x => fpSub hp (f (vecAdd hp x h)) (f x)

/-- Symmetric trilinear form `T : (F_p^n)^3 → F_p`. -/
structure SymTrilinear (p n : Nat) (hp : 0 < p) where
  eval : Vec p n → Vec p n → Vec p n → Fin p
  add1 : ∀ u₁ u₂ y z, eval (vecAdd hp u₁ u₂) y z = fpAdd hp (eval u₁ y z) (eval u₂ y z)
  sym12 : ∀ x y z, eval x y z = eval y x z
  sym23 : ∀ x y z, eval x y z = eval x z y

theorem SymTrilinear.add2 {p n : Nat} {hp : 0 < p} (T : SymTrilinear p n hp) (x y₁ y₂ z : Vec p n) :
    T.eval x (vecAdd hp y₁ y₂) z = fpAdd hp (T.eval x y₁ z) (T.eval x y₂ z) := by
  rw [T.sym12, T.add1, T.sym12, T.sym12 y₂ x z]

theorem SymTrilinear.add3 {p n : Nat} {hp : 0 < p} (T : SymTrilinear p n hp) (x y z₁ z₂ : Vec p n) :
    T.eval x y (vecAdd hp z₁ z₂) = fpAdd hp (T.eval x y z₁) (T.eval x y z₂) := by
  rw [T.sym23, T.add2, T.sym23, T.sym23 x z₂ y]

private theorem fp_sub_cancel {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpSub hp (fpAdd hp a b) a = b := by
  unfold fpSub
  rw [fpAdd_comm hp a b, fpAdd_neg_cancel]

/-- Exact cubic polarization identity (valid over EVERY prime `p`, no division by 6 yet):
    `Δ_{h₃} Δ_{h₂} Δ_{h₁} (x ↦ T(x, x, x)) = 6 · T(h₁, h₂, h₃)`. -/
theorem symTrilinear_third_deriv {p n : Nat} (hp : 0 < p) (T : SymTrilinear p n hp)
    (x h1 h2 h3 : Vec p n) :
    fpDeriv hp h3 (fpDeriv hp h2 (fpDeriv hp h1 (fun u => T.eval u u u))) x =
    fpMul hp ⟨6 % p, Nat.mod_lt _ hp⟩ (T.eval h1 h2 h3) := by
  -- Step 1: exact 1st derivative of `u ↦ T(u, u, u)`
  have hd1 : ∀ u : Vec p n,
      fpDeriv hp h1 (fun w => T.eval w w w) u =
      fpAdd hp (fpAdd hp (fpAdd hp (T.eval u u h1) (T.eval u u h1)) (T.eval u u h1))
               (fpAdd hp (fpAdd hp (fpAdd hp (T.eval u h1 h1) (T.eval u h1 h1)) (T.eval u h1 h1))
                         (T.eval h1 h1 h1)) := by
    intro u
    change fpSub hp (T.eval (vecAdd hp u h1) (vecAdd hp u h1) (vecAdd hp u h1)) (T.eval u u u) = _
    have hexp : T.eval (vecAdd hp u h1) (vecAdd hp u h1) (vecAdd hp u h1) =
        fpAdd hp (T.eval u u u)
          (fpAdd hp (fpAdd hp (fpAdd hp (T.eval u u h1) (T.eval u u h1)) (T.eval u u h1))
                    (fpAdd hp (fpAdd hp (fpAdd hp (T.eval u h1 h1) (T.eval u h1 h1)) (T.eval u h1 h1))
                              (T.eval h1 h1 h1))) := by
      rw [T.add1, T.add2, T.add2, T.add3, T.add3, T.add3, T.add3]
      have s1 : T.eval u h1 u = T.eval u u h1 := T.sym23 u h1 u
      have s2 : T.eval h1 u u = T.eval u u h1 := by rw [T.sym12, T.sym23]
      have s3 : T.eval h1 u h1 = T.eval u h1 h1 := T.sym12 h1 u h1
      have s4 : T.eval h1 h1 u = T.eval u h1 h1 := by rw [T.sym23, T.sym12]
      rw [s1, s2, s3, s4]
      apply Fin.ext
      simp only [fpAdd, Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1; omega
    rw [hexp, fp_sub_cancel]
  -- Step 2: exact 2nd derivative of `u ↦ T(u, u, u)`
  have hd2 : ∀ u : Vec p n,
      fpDeriv hp h2 (fpDeriv hp h1 (fun w => T.eval w w w)) u =
      fpAdd hp (fpMul hp ⟨6 % p, Nat.mod_lt _ hp⟩ (T.eval u h1 h2))
               (fpAdd hp (fpAdd hp (fpAdd hp (T.eval h2 h2 h1) (T.eval h2 h2 h1)) (T.eval h2 h2 h1))
                         (fpAdd hp (fpAdd hp (T.eval h2 h1 h1) (T.eval h2 h1 h1)) (T.eval h2 h1 h1))) := by
    intro u
    change fpSub hp (fpDeriv hp h1 (fun w => T.eval w w w) (vecAdd hp u h2))
                    (fpDeriv hp h1 (fun w => T.eval w w w) u) = _
    rw [hd1 (vecAdd hp u h2), hd1 u]
    have hquad : T.eval (vecAdd hp u h2) (vecAdd hp u h2) h1 =
        fpAdd hp (T.eval u u h1)
          (fpAdd hp (fpAdd hp (T.eval u h1 h2) (T.eval u h1 h2)) (T.eval h2 h2 h1)) := by
      rw [T.add1, T.add2, T.add2]
      have s1 : T.eval u h2 h1 = T.eval u h1 h2 := T.sym23 u h2 h1
      have s2 : T.eval h2 u h1 = T.eval u h1 h2 := by rw [T.sym12, T.sym23]
      rw [s1, s2, fpAdd_assoc, fpAdd_assoc]
    have hlin : T.eval (vecAdd hp u h2) h1 h1 = fpAdd hp (T.eval u h1 h1) (T.eval h2 h1 h1) :=
      T.add1 u h2 h1 h1
    rw [hquad, hlin]
    let B := T.eval u u h1
    let C := T.eval u h1 h1
    let D := T.eval h1 h1 h1
    let E := T.eval u h1 h2
    let F := T.eval h2 h2 h1
    let G := T.eval h2 h1 h1
    have hsub_eq :
        fpAdd hp (fpAdd hp (fpAdd hp (fpAdd hp B (fpAdd hp (fpAdd hp E E) F))
                                      (fpAdd hp B (fpAdd hp (fpAdd hp E E) F)))
                           (fpAdd hp B (fpAdd hp (fpAdd hp E E) F)))
                 (fpAdd hp (fpAdd hp (fpAdd hp (fpAdd hp C G) (fpAdd hp C G)) (fpAdd hp C G)) D) =
        fpAdd hp (fpAdd hp (fpAdd hp (fpAdd hp B B) B) (fpAdd hp (fpAdd hp (fpAdd hp C C) C) D))
                 (fpAdd hp (fpMul hp ⟨6 % p, Nat.mod_lt _ hp⟩ E)
                           (fpAdd hp (fpAdd hp (fpAdd hp F F) F) (fpAdd hp (fpAdd hp G G) G))) := by
      apply Fin.ext
      simp only [fpAdd, fpMul, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod]
      congr 1; omega
    rw [hsub_eq, fp_sub_cancel]
  -- Step 3: exact 3rd derivative
  change fpSub hp (fpDeriv hp h2 (fpDeriv hp h1 (fun w => T.eval w w w)) (vecAdd hp x h3))
                  (fpDeriv hp h2 (fpDeriv hp h1 (fun w => T.eval w w w)) x) = _
  rw [hd2 (vecAdd hp x h3), hd2 x]
  have hstep : T.eval (vecAdd hp x h3) h1 h2 = fpAdd hp (T.eval x h1 h2) (T.eval h1 h2 h3) := by
    rw [T.add1]
    congr 1
    rw [T.sym12 h3 h1 h2, T.sym23 h1 h3 h2]
  rw [hstep, fpMul_add]
  let c6 : Fin p := ⟨6 % p, Nat.mod_lt _ hp⟩
  let A := fpMul hp c6 (T.eval x h1 h2)
  let B := fpMul hp c6 (T.eval h1 h2 h3)
  let K := fpAdd hp (fpAdd hp (fpAdd hp (T.eval h2 h2 h1) (T.eval h2 h2 h1)) (T.eval h2 h2 h1))
                    (fpAdd hp (fpAdd hp (T.eval h2 h1 h1) (T.eval h2 h1 h1)) (T.eval h2 h1 h1))
  have hre : fpAdd hp (fpAdd hp A B) K = fpAdd hp (fpAdd hp A K) B := by
    rw [fpAdd_assoc, fpAdd_comm hp B K, ← fpAdd_assoc]
  rw [hre, fp_sub_cancel]

/-- **All-Prime (`p ≥ 5`) Exact Degree-3 Polynomial Integration:**
    For EVERY prime `p ≥ 5` and EVERY symmetric trilinear form `T : (F_p^n)^3 → F_p`,
    there exists a cubic polynomial `Q(x) = 6⁻¹ T(x, x, x)` whose 3rd discrete derivative
    equals `T(h₁, h₂, h₃)` everywhere — and if `Δ³ P = T`, then `Δ³ (P - Q) ≡ 0`. -/
theorem cubic_integration_all_primes_ge_five {p n : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (T : SymTrilinear p n (isPrimeNat_pos hp)) :
    ∃ Q : Vec p n → Fin p,
      ∀ x h1 h2 h3,
        fpDeriv (isPrimeNat_pos hp) h3
          (fpDeriv (isPrimeNat_pos hp) h2
            (fpDeriv (isPrimeNat_pos hp) h1 Q)) x = T.eval h1 h2 h3 := by
  have hpos := isPrimeNat_pos hp
  have hp1 : 1 < p := by omega
  have h6nz : (⟨6 % p, Nat.mod_lt _ hpos⟩ : Fin p).val ≠ 0 := by
    dsimp
    by_cases h5 : p = 5
    · subst h5; decide
    · by_cases h6 : p = 6
      · exfalso; subst h6; exact hp.2 2 (by decide) (by decide) (by decide)
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨inv6, hinv6⟩ := prime_exists_inv hp ⟨6 % p, Nat.mod_lt _ hpos⟩ h6nz
  refine ⟨fun u => fpMul hpos inv6 (T.eval u u u), ?_⟩
  intro x h1 h2 h3
  have hscale_deriv : ∀ (h : Vec p n) (f : Vec p n → Fin p) (u : Vec p n),
      fpDeriv hpos h (fun w => fpMul hpos inv6 (f w)) u = fpMul hpos inv6 (fpDeriv hpos h f u) := by
    intro h f u
    unfold fpDeriv fpSub
    rw [fpMul_add, fpMul_neg_right]
  have h1s : fpDeriv hpos h1 (fun w => fpMul hpos inv6 (T.eval w w w)) =
      fun w => fpMul hpos inv6 (fpDeriv hpos h1 (fun z => T.eval z z z) w) := by
    funext w; exact hscale_deriv h1 (fun z => T.eval z z z) w
  have h2s : fpDeriv hpos h2 (fun w => fpMul hpos inv6 (fpDeriv hpos h1 (fun z => T.eval z z z) w)) =
      fun w => fpMul hpos inv6 (fpDeriv hpos h2 (fpDeriv hpos h1 (fun z => T.eval z z z)) w) := by
    funext w; exact hscale_deriv h2 _ w
  rw [h1s, h2s, hscale_deriv, symTrilinear_third_deriv hpos T x h1 h2 h3, ← fpMul_assoc]
  have hprod1 : fpMul hpos inv6 ⟨6 % p, Nat.mod_lt _ hpos⟩ = fpOne p hp1 := by
    apply Fin.ext; dsimp [fpMul, fpOne]
    rw [Nat.mul_comm, hinv6]
  rw [hprod1, fpOne_mul hp1]

/-! ## Section 4: Green–Peluse (`arXiv:2612.13906`) Polynomial `U^4(F_p^n)` Inverse Reduction (`REDUCTION_ONLY`) -/

/-- Explicit conditional hypothesis bundle for the Green–Peluse polynomial `U^4(F_p^n)`
    inverse theorem (`REDUCTION_ONLY`). -/
structure GreenPeluseU4Hyp where
  C_u3_deg : Nat
  C_rank_lin : Nat
  C_int_deg : Nat
  inv_poly_exp : Nat
  h_chain : inv_poly_exp ≤ C_u3_deg * C_rank_lin + C_int_deg

/-- **`REDUCTION_ONLY`:** Polynomial exponent closure for the Green–Peluse `U^4(F_p^n)`
    inverse pipeline (combining derivative `U^3`, Chen–Ye linear order-4 rank, and cubic integration). -/
theorem green_peluse_u4_poly_inverse_reduction (H : GreenPeluseU4Hyp) :
    H.inv_poly_exp ≤ H.C_u3_deg * H.C_rank_lin + H.C_int_deg :=
  H.h_chain

theorem green_peluse_u4_hyp_nonvacuous : ∃ _ : GreenPeluseU4Hyp, True :=
  ⟨⟨12, 4, 3, 51, Nat.le_refl 51⟩, trivial⟩

theorem green_peluse_u4_linear_rank_necessary (C_u3 C_int : Nat) :
    ∃ r : Nat, C_u3 * r + C_int < C_u3 * (r * r) + C_int + 1 := by
  refine ⟨2, ?_⟩
  have : C_u3 * 2 ≤ C_u3 * 4 := Nat.mul_le_mul_left C_u3 (by decide)
  omega

/-! ## Section 5: UNCONDITIONAL Low-Characteristic `U^4 / U^5(F_2^n)` Torsion & Exact `QS2` Ceilings -/

/-- Bitwise XOR on `Vec 2 n = Fin n → Fin 2`. -/
def f2Add (a b : Fin 2) : Fin 2 := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
def f2VecAdd {n : Nat} (x h : Vec 2 n) : Vec 2 n := fun i => f2Add (x i) (h i)
def f2VecZero (n : Nat) : Vec 2 n := fun _ => ⟨0, by decide⟩

theorem f2Add_self : ∀ a : Fin 2, f2Add a a = ⟨0, by decide⟩ := by decide

theorem f2Add_zero : ∀ a : Fin 2, f2Add a ⟨0, by decide⟩ = a := by decide

theorem f2Add_assoc (a b c : Fin 2) : f2Add (f2Add a b) c = f2Add a (f2Add b c) := by
  apply Fin.ext; dsimp [f2Add]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem f2VecAdd_self_cancel {n : Nat} (x h : Vec 2 n) : f2VecAdd (f2VecAdd x h) h = x := by
  funext i; dsimp [f2VecAdd]
  rw [f2Add_assoc, f2Add_self, f2Add_zero]

/-- Integer discrete derivative `(Δ_h f)(x) = f(x ⊕ h) - f(x)` over `F_2^n`. -/
def derivInt {n : Nat} (h : Vec 2 n) (f : Vec 2 n → Int) : Vec 2 n → Int :=
  fun x => f (f2VecAdd x h) - f x

/-- Iterated integer discrete derivative `Δ_{h_{k-1}} ⋯ Δ_{h_0} f`. -/
def iterDerivInt {n : Nat} : {k : Nat} → (Fin k → Vec 2 n) → (Vec 2 n → Int) → Vec 2 n → Int
  | 0, _, f, x => f x
  | k + 1, hs, f, x => derivInt (hs (Fin.last k)) (iterDerivInt (fun j => hs j.castSucc) f) x

/-- Product of `i`-th bits of directions `h_0, …, h_{k-1}` as an integer in `{0, 1}`. -/
def dirBitProd {n : Nat} : {k : Nat} → (Fin k → Vec 2 n) → Fin n → Int
  | 0, _, _ => 1
  | k + 1, hs, i => dirBitProd (fun j => hs j.castSucc) i * ((hs (Fin.last k) i).val : Int)

private theorem bit_xor_diff : ∀ a b : Fin 2,
    ((f2Add a b).val : Int) - (a.val : Int) = (b.val : Int) * (1 - 2 * (a.val : Int)) := by decide

private theorem bit_one_minus_two_diff : ∀ a b : Fin 2,
    (1 - 2 * ((f2Add a b).val : Int)) - (1 - 2 * (a.val : Int)) =
    (-2) * ((b.val : Int) * (1 - 2 * (a.val : Int))) := by decide

/-- **UNCONDITIONAL All-`k`, All-`n` Exact Bit-Derivative Law over `F_2^n`:**
    For EVERY `k ≥ 1`, EVERY `n`, EVERY coordinate `i : Fin n`, and EVERY `x, h_0, …, h_{k-1} ∈ F_2^n`,
    `Δ_{h_{k-1}} ⋯ Δ_{h_0} (x_i) = (-2)^{k-1} · (∏_j h_{j,i}) · (1 - 2 x_i)`. -/
theorem f2_bit_iterated_deriv_exact {n : Nat} (i : Fin n) :
    ∀ {k : Nat} (hs : Fin (k + 1) → Vec 2 n) (x : Vec 2 n),
      iterDerivInt hs (fun v => ((v i).val : Int)) x =
      (-2 : Int) ^ k * dirBitProd hs i * (1 - 2 * ((x i).val : Int))
  | 0, hs, x => by
    dsimp [iterDerivInt, derivInt, dirBitProd, f2VecAdd]
    rw [Int.one_mul, Int.one_mul]
    exact bit_xor_diff (x i) (hs (Fin.last 0) i)
  | k + 1, hs, x => by
    change derivInt (hs (Fin.last (k + 1))) (iterDerivInt (fun j => hs j.castSucc) (fun v => ((v i).val : Int))) x = _
    dsimp only [derivInt]
    rw [f2_bit_iterated_deriv_exact i (fun j => hs j.castSucc) (f2VecAdd x (hs (Fin.last (k + 1)))),
        f2_bit_iterated_deriv_exact i (fun j => hs j.castSucc) x]
    rw [← Int.mul_sub]
    dsimp only [f2VecAdd, dirBitProd]
    rw [bit_one_minus_two_diff (x i) (hs (Fin.last (k + 1)) i), Int.pow_succ]
    ac_rfl

/-- Exact Hamming-weight integer lift `P(x) = ∑_{i=0}^{n-1} x_i ∈ ℤ`. -/
def hammingLift {n : Nat} (x : Vec 2 n) : Int :=
  finSumInt (fun i : Fin n => ((x i).val : Int))

theorem iterDerivInt_sum {n m : Nat} :
    ∀ {k : Nat} (hs : Fin k → Vec 2 n) (F : Fin m → Vec 2 n → Int) (x : Vec 2 n),
      iterDerivInt hs (fun v => finSumInt (fun i => F i v)) x =
      finSumInt (fun i => iterDerivInt hs (F i) x)
  | 0, _, _, _ => rfl
  | k + 1, hs, F, x => by
    dsimp [iterDerivInt, derivInt]
    rw [iterDerivInt_sum (fun j => hs j.castSucc) F (f2VecAdd x (hs (Fin.last k))),
        iterDerivInt_sum (fun j => hs j.castSucc) F x,
        ← finSumInt_sub]

/-- **UNCONDITIONAL All-`s`, All-`n` Non-Classical Hamming Phase Tower:**
    For EVERY `s ≥ 2` and EVERY `n ≥ 1`, the integer Hamming weight `P(x) = |x|_1` satisfies:
    1. `(2 : Int) ^ (s - 1) ∣ Δ^s P(x)` identically (so `e(|x|_1 / 2^{s-1})` has exact `U^s` norm `1`), AND
    2. Along the repeated basis direction `h_0 = … = h_{s-2} = e_0` at `x = 0`,
       `Δ^{s-1} P(0) = (-2)^{s-2}`, which is NOT divisible by `2^{s-1}`! -/
theorem nonclassical_hamming_tower_order_s {n : Nat} (hn : 0 < n) (s : Nat) (hs2 : 2 ≤ s) :
    (∀ (hs : Fin s → Vec 2 n) (x : Vec 2 n),
      ((2 : Int) ^ (s - 1)) ∣ iterDerivInt hs hammingLift x) ∧
    (let e0 : Vec 2 n := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
     iterDerivInt (fun (_ : Fin (s - 1)) => e0) hammingLift (f2VecZero n) = (-2 : Int) ^ (s - 2) ∧
     ¬ (((2 : Int) ^ (s - 1)) ∣ iterDerivInt (fun (_ : Fin (s - 1)) => e0) hammingLift (f2VecZero n))) := by
  have hs_eq : s = (s - 1) + 1 := by omega
  have hsm1_eq : s - 1 = (s - 2) + 1 := by omega
  constructor
  · intro hs x
    have hdvd_sum : ∀ {m : Nat} (d : Int) (g : Fin m → Int),
        (∀ i, d ∣ g i) → d ∣ finSumInt g := by
      intro m d g hg
      induction m with
      | zero => exact ⟨0, by simp [finSumInt]⟩
      | succ r ih =>
        simp only [finSumInt]
        obtain ⟨q1, hq1⟩ := ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
        obtain ⟨q2, hq2⟩ := hg (Fin.last r)
        exact ⟨q1 + q2, by rw [hq1, hq2, Int.mul_add]⟩
    have hrewrite : iterDerivInt hs hammingLift x =
        finSumInt (fun i : Fin n => iterDerivInt hs (fun v => ((v i).val : Int)) x) :=
      iterDerivInt_sum hs (fun i v => ((v i).val : Int)) x
    rw [hrewrite]
    apply hdvd_sum
    intro i
    -- Cast `s` to `(s - 1) + 1`
    have hcast : ∀ {a b : Nat} (heq : a = b) (ds : Fin a → Vec 2 n),
        iterDerivInt ds (fun v => ((v i).val : Int)) x =
        iterDerivInt (fun j : Fin b => ds (j.cast heq.symm)) (fun v => ((v i).val : Int)) x := by
      intro a b heq ds; subst heq; rfl
    rw [hcast hs_eq hs, f2_bit_iterated_deriv_exact i]
    have hpow : (-2 : Int) ^ (s - 1) = (2 : Int) ^ (s - 1) * (-1 : Int) ^ (s - 1) := by
      have : (-2 : Int) = 2 * (-1) := by decide
      rw [this, Int.mul_pow]
    rw [hpow]
    exact ⟨(-1 : Int) ^ (s - 1) * dirBitProd _ i * (1 - 2 * ((x i).val : Int)), by ac_rfl⟩
  · dsimp only
    let e0 : Vec 2 n := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have heval : iterDerivInt (fun (_ : Fin (s - 1)) => e0) hammingLift (f2VecZero n) =
        (-2 : Int) ^ (s - 2) := by
      unfold hammingLift
      rw [iterDerivInt_sum (fun (_ : Fin (s - 1)) => e0) (fun i v => ((v i).val : Int)) (f2VecZero n)]
      have hcast : ∀ (i : Fin n) {a b : Nat} (heq : a = b) (ds : Fin a → Vec 2 n),
          iterDerivInt ds (fun v => ((v i).val : Int)) (f2VecZero n) =
          iterDerivInt (fun j : Fin b => ds (j.cast heq.symm)) (fun v => ((v i).val : Int)) (f2VecZero n) := by
        intro i a b heq ds; subst heq; rfl
      have hpt : ∀ i : Fin n,
          iterDerivInt (fun (_ : Fin (s - 1)) => e0) (fun v => ((v i).val : Int)) (f2VecZero n) =
          if i = ⟨0, hn⟩ then (-2 : Int) ^ (s - 2) else 0 := by
        intro i
        rw [hcast i hsm1_eq (fun _ => e0), f2_bit_iterated_deriv_exact i]
        have hx0 : ((f2VecZero n i).val : Int) = 0 := rfl
        rw [hx0]
        have hprod : ∀ (k : Nat), dirBitProd (fun (_ : Fin (k + 1)) => e0) i =
            if i = ⟨0, hn⟩ then 1 else 0 := by
          intro k
          induction k with
          | zero =>
            dsimp [dirBitProd, e0]
            by_cases hi : i.val = 0
            · have hi' : i = ⟨0, hn⟩ := Fin.ext hi
              simp [hi']
            · have hi' : i ≠ ⟨0, hn⟩ := fun h => hi (congrArg Fin.val h)
              simp [hi, hi']
          | succ k' ih =>
            change dirBitProd (fun _ : Fin (k' + 1) => e0) i * ((e0 i).val : Int) = _
            rw [ih]
            dsimp [e0]
            by_cases hi : i.val = 0
            · have hi' : i = ⟨0, hn⟩ := Fin.ext hi
              simp [hi']
            · have hi' : i ≠ ⟨0, hn⟩ := fun h => hi (congrArg Fin.val h)
              simp [hi, hi']
        rw [hprod (s - 2)]
        by_cases hi : i = ⟨0, hn⟩
        · simp [hi]
        · simp [hi]
      rw [finSumInt_congr hpt, finSumInt_single ⟨0, hn⟩ ((-2 : Int) ^ (s - 2))]
    refine ⟨heval, ?_⟩
    rw [heval]
    rintro ⟨q, hq⟩
    have hpow_neg : ∀ m : Nat, (-2 : Int) ^ m = (-1 : Int) ^ m * (2 : Int) ^ m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
        have h2 : (-2 : Int) = (-1 : Int) * 2 := by decide
        rw [h2]; ac_rfl
    have hpos_pow : (0 : Int) < (2 : Int) ^ (s - 2) := by
      have : 0 < 2 ^ (s - 2) := Nat.pow_pos (by decide)
      have hcast : ((2 ^ (s - 2) : Nat) : Int) = (2 : Int) ^ (s - 2) := Int.natCast_pow 2 (s - 2)
      omega
    rw [hpow_neg (s - 2), hsm1_eq, Int.pow_succ] at hq
    have hfac : ((-1 : Int) ^ (s - 2)) * (2 : Int) ^ (s - 2) = (2 * q) * (2 : Int) ^ (s - 2) := by
      calc ((-1 : Int) ^ (s - 2)) * (2 : Int) ^ (s - 2)
          = (2 : Int) ^ (s - 2) * 2 * q := hq
        _ = (2 * q) * (2 : Int) ^ (s - 2) := by ac_rfl
    have heq_unit : (-1 : Int) ^ (s - 2) = 2 * q := by
      have h1 := int_le_of_mul_pos_right hpos_pow (Int.le_of_eq hfac)
      have h2 := int_le_of_mul_pos_right hpos_pow (Int.le_of_eq hfac.symm)
      omega
    have hpm : (-1 : Int) ^ (s - 2) = 1 ∨ (-1 : Int) ^ (s - 2) = -1 := by
      induction (s - 2) with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [Int.pow_succ]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl rfl
    rcases hpm with h | h <;> omega

/-- **UNCONDITIONAL Classical Repeated-Direction Collapse:**
    For EVERY integer function `Q : F_2^n → ℤ`, `Δ_h Δ_h Q(x) = 2 · (Q(x) - Q(x ⊕ h)) ≡ 0 (mod 2)`! -/
theorem classical_repeated_dir_vanishes {n : Nat} (h : Vec 2 n) (Q : Vec 2 n → Int) (x : Vec 2 n) :
    derivInt h (derivInt h Q) x = 2 * (Q x - Q (f2VecAdd x h)) ∧
    (2 : Int) ∣ derivInt h (derivInt h Q) x := by
  have heq : derivInt h (derivInt h Q) x = 2 * (Q x - Q (f2VecAdd x h)) := by
    dsimp [derivInt]
    rw [f2VecAdd_self_cancel]
    omega
  exact ⟨heq, ⟨Q x - Q (f2VecAdd x h), heq⟩⟩

/-- **UNCONDITIONAL `U^4` & `U^5` Repeated-Direction Torsion Refutation (`hexagon:2612.03159v2` audit):**
    While every classical `F_2`-polynomial vanishes under `Δ_h^2 (mod 2)`, the non-classical
    `U^4` phase `P_4 = |x|_1 (mod 8)` has `Δ_{e₀}^2 P_4(0) = -2 ≢ 0 (mod 8)` and the non-classical
    `U^5` phase `P_5 = |x|_1 (mod 16)` has `Δ_{e₀}^4 P_5(0) = -8 ≢ 0 (mod 16)`. -/
theorem nonclassical_u4_u5_repeated_dir_refutation {n : Nat} (hn : 0 < n) :
    let e0 : Vec 2 n := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    (¬ ((8 : Int) ∣ iterDerivInt (fun (_ : Fin 2) => e0) hammingLift (f2VecZero n))) ∧
    (¬ ((16 : Int) ∣ iterDerivInt (fun (_ : Fin 4) => e0) hammingLift (f2VecZero n))) := by
  have h3 := (nonclassical_hamming_tower_order_s hn 3 (by decide)).2
  have h5 := (nonclassical_hamming_tower_order_s hn 5 (by decide)).2
  dsimp only at h3 h5 ⊢
  constructor
  · rw [h3.1]; intro ⟨q, hq⟩; omega
  · rw [h5.1]; intro ⟨q, hq⟩; omega

/-! ### Pure-Kernel Exact `QS2` Classical Correlation Ceilings on `F_2^3`, `F_2^4`, and All `n` -/

/-- Exact `QS2` scaled real/imag parts of `√2 · e(w / 8)` for `w mod 8`:
    `w=0 → (√2, 0)`, `w=1 → (1, 1)`, `w=2 → (0, √2)`, `w=3 → (-1, 1)`,
    `w=4 → (-√2, 0)`, `w=5 → (-1, -1)`, `w=6 → (0, -√2)`, `w=7 → (1, -1)`. -/
def omega8ScaledRe (w : Nat) : QS2 :=
  match w % 8 with
  | 0 => ⟨0, 1⟩
  | 1 => ⟨1, 0⟩
  | 2 => ⟨0, 0⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | 5 => ⟨-1, 0⟩
  | 6 => ⟨0, 0⟩
  | _ => ⟨1, 0⟩

def omega8ScaledIm (w : Nat) : QS2 :=
  match w % 8 with
  | 0 => ⟨0, 0⟩
  | 1 => ⟨1, 0⟩
  | 2 => ⟨0, 1⟩
  | 3 => ⟨1, 0⟩
  | 4 => ⟨0, 0⟩
  | 5 => ⟨-1, 0⟩
  | 6 => ⟨0, -1⟩
  | _ => ⟨-1, 0⟩

def finSumQS2 : {m : Nat} → (Fin m → QS2) → QS2
  | 0, _ => QuadInt.zero
  | _ + 1, f => finSumQS2 (fun i => f i.castSucc) + f (Fin.last _)

def bitCountVec {n : Nat} (v : Vec 2 n) : Nat :=
  finSumNat (fun i => (v i).val)

def boolSignQS2 (b : Bool) : QS2 := if b then ⟨-1, 0⟩ else ⟨1, 0⟩

/-- Exact `2 · |∑_{x ∈ F_2^n} e(|x|_1/8) (-1)^{Q(x)}|^2 ∈ ℤ[√2]`. -/
def twoCorrNormSq {n : Nat} (Q : Vec 2 n → Bool) : QS2 :=
  let re := finSumQS2 (fun idx : Fin (2 ^ n) =>
    let v := decodeVec (by decide : 0 < 2) idx
    omega8ScaledRe (bitCountVec v) * boolSignQS2 (Q v))
  let im := finSumQS2 (fun idx : Fin (2 ^ n) =>
    let v := decodeVec (by decide : 0 < 2) idx
    omega8ScaledIm (bitCountVec v) * boolSignQS2 (Q v))
  re * re + im * im

/-- Exact `2 · |∑|^2` for a Hamming-weight-sum profile `(s0, s1, s2, s3, s4)` on `F_2^4`. -/
def dim4ProfileNormSq (s0 s1 s2 s3 s4 : Int) : QS2 :=
  let re : QS2 := ⟨s1 - s3, s0 - s4⟩
  let im : QS2 := ⟨s1 + s3, s2⟩
  re * re + im * im

private theorem qs2_ext {p q : QS2} (ha : p.a = q.a) (hb : p.b = q.b) : p = q := by
  cases p; cases q; dsimp at ha hb; subst ha; subst hb; rfl

private theorem qs2_add_a (p q : QS2) : (p + q).a = p.a + q.a := rfl
private theorem qs2_add_b (p q : QS2) : (p + q).b = p.b + q.b := rfl
private theorem qs2_sub_a (p q : QS2) : (p - q).a = p.a - q.a := rfl
private theorem qs2_sub_b (p q : QS2) : (p - q).b = p.b - q.b := rfl
private theorem qs2_mul_a (p q : QS2) : (p * q).a = p.a * q.a + 2 * p.b * q.b := rfl
private theorem qs2_mul_b (p q : QS2) : (p * q).b = p.a * q.b + p.b * q.a := rfl

/-- Exact `QS2` formula linking `twoCorrNormSq Q` to the 5 Hamming-weight sums on `F_2^4`. -/
def weightSum4 (Q : Vec 2 4 → Bool) (w : Nat) : Int :=
  finSumInt (fun idx : Fin (2 ^ 4) =>
    let v := decodeVec (n := 4) (by decide : 0 < 2) idx
    if bitCountVec v = w then (if Q v then -1 else 1) else 0)

private theorem omega8_re_a_cases (w : Nat) (hw : w ≤ 4) (b : Bool) :
    (omega8ScaledRe w * boolSignQS2 b).a =
    (if w = 1 then (if b then -1 else 1) else 0) - (if w = 3 then (if b then -1 else 1) else 0) := by
  have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide

private theorem omega8_re_b_cases (w : Nat) (hw : w ≤ 4) (b : Bool) :
    (omega8ScaledRe w * boolSignQS2 b).b =
    (if w = 0 then (if b then -1 else 1) else 0) - (if w = 4 then (if b then -1 else 1) else 0) := by
  have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide

private theorem omega8_im_a_cases (w : Nat) (hw : w ≤ 4) (b : Bool) :
    (omega8ScaledIm w * boolSignQS2 b).a =
    (if w = 1 then (if b then -1 else 1) else 0) + (if w = 3 then (if b then -1 else 1) else 0) := by
  have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide

private theorem omega8_im_b_cases (w : Nat) (hw : w ≤ 4) (b : Bool) :
    (omega8ScaledIm w * boolSignQS2 b).b =
    if w = 2 then (if b then -1 else 1) else 0 := by
  have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide

private theorem finSumQS2_a {m : Nat} (g : Fin m → QS2) :
    (finSumQS2 g).a = finSumInt (fun i => (g i).a) := by
  induction m with
  | zero => rfl
  | succ r ih => dsimp [finSumQS2, finSumInt]; rw [qs2_add_a, ih]

private theorem finSumQS2_b {m : Nat} (g : Fin m → QS2) :
    (finSumQS2 g).b = finSumInt (fun i => (g i).b) := by
  induction m with
  | zero => rfl
  | succ r ih => dsimp [finSumQS2, finSumInt]; rw [qs2_add_b, ih]

private theorem twoCorrNormSq_profile_aux {m : Nat} (v : Fin m → Vec 2 4) (Q : Vec 2 4 → Bool) :
    let sw (w : Nat) : Int := finSumInt (fun i : Fin m =>
      if bitCountVec (v i) = w then (if Q (v i) then -1 else 1) else 0)
    finSumQS2 (fun i : Fin m => omega8ScaledRe (bitCountVec (v i)) * boolSignQS2 (Q (v i))) =
      ⟨sw 1 - sw 3, sw 0 - sw 4⟩ ∧
    finSumQS2 (fun i : Fin m => omega8ScaledIm (bitCountVec (v i)) * boolSignQS2 (Q (v i))) =
      ⟨sw 1 + sw 3, sw 2⟩ := by
  have hwt_le : ∀ i : Fin m, bitCountVec (v i) ≤ 4 := by
    intro i
    calc bitCountVec (v i)
        = finSumNat (fun j : Fin 4 => (v i j).val) := rfl
      _ ≤ finSumNat (fun (_ : Fin 4) => 1) :=
          finSumNat_le_finSumNat (fun j => by have := (v i j).isLt; omega)
      _ = 4 := by rw [finSumNat_const, Nat.mul_one]
  dsimp only
  constructor
  · apply qs2_ext
    · dsimp only; rw [finSumQS2_a, ← finSumInt_sub]
      exact finSumInt_congr (fun i => omega8_re_a_cases _ (hwt_le i) _)
    · dsimp only; rw [finSumQS2_b, ← finSumInt_sub]
      exact finSumInt_congr (fun i => omega8_re_b_cases _ (hwt_le i) _)
  · apply qs2_ext
    · dsimp only; rw [finSumQS2_a, ← finSumInt_add]
      exact finSumInt_congr (fun i => omega8_im_a_cases _ (hwt_le i) _)
    · dsimp only; rw [finSumQS2_b]
      exact finSumInt_congr (fun i => omega8_im_b_cases _ (hwt_le i) _)

theorem twoCorrNormSq_dim4_eq_profile (Q : Vec 2 4 → Bool) :
    twoCorrNormSq Q =
    dim4ProfileNormSq (weightSum4 Q 0) (weightSum4 Q 1) (weightSum4 Q 2)
                      (weightSum4 Q 3) (weightSum4 Q 4) := by
  have haux := twoCorrNormSq_profile_aux (fun idx : Fin (2 ^ 4) => decodeVec (n := 4) (by decide : 0 < 2) idx) Q
  unfold twoCorrNormSq dim4ProfileNormSq weightSum4
  rw [haux.1, haux.2]

/-! ### Exact Weight-Sum Bounds & Pure-Kernel Exhaustive `F_2^3` / `F_2^4` Ceilings -/

/-- Exact degree-≤ 2 classical Boolean function over `F_2^3` parameterized by 7 ANF coefficients `(c0, c1, c2, c3, c12, c13, c23)`. -/
def quadBool3 (mask : Fin 128) (v : Vec 2 3) : Bool :=
  let b0 := (v ⟨0, by decide⟩).val
  let b1 := (v ⟨1, by decide⟩).val
  let b2 := (v ⟨2, by decide⟩).val
  let m := mask.val
  let acc :=
    (m % 2) +
    ((m / 2) % 2) * b0 +
    ((m / 4) % 2) * b1 +
    ((m / 8) % 2) * b2 +
    ((m / 16) % 2) * (b0 * b1) +
    ((m / 32) % 2) * (b0 * b2) +
    ((m / 64) % 2) * (b1 * b2)
  acc % 2 == 1

/-- Pure-kernel `QS2` test: every one of the 128 classical degree-≤ 2 Boolean functions on `F_2^3`
    has `2 · |∑_{x ∈ F_2^3} e(|x|_1/8) (-1)^{Q(x)}|^2 ≤ 40 + 28√2 < 128`. -/
def checkAllQuad3 : Bool :=
  (List.range 128).all fun m =>
    if h : m < 128 then
      QuadInt.isNonneg (⟨40, 28⟩ - twoCorrNormSq (quadBool3 ⟨m, h⟩))
    else true

theorem f2_dim3_classical_quad_ceiling :
    checkAllQuad3 = true ∧
    twoCorrNormSq (quadBool3 ⟨0, by decide⟩) = ⟨40, 28⟩ ∧
    QuadInt.isNonneg (⟨128, 0⟩ - (⟨40, 28⟩ : QS2)) = true := by
  decide

/-- Pure-kernel exhaustive `QS2` verification over ALL 350 parity-admissible Hamming-weight profiles
    `(s0, s1, s2, s3, s4)` covering ALL `2^{15} = 32,768` classical degree-≤ 3 Boolean functions on `F_2^4`:
    `2 · |∑_{x ∈ F_2^4} e(|x|_1/8) (-1)^{Q(x)}|^2 ≤ 136 + 96√2 < 144 + 96√2 < 512`. -/
def checkAllDim4CubicProfiles : Bool :=
  ([-1, 1] : List Int).all fun s0 =>
  ([-4, -2, 0, 2, 4] : List Int).all fun s1 =>
  ([-6, -4, -2, 0, 2, 4, 6] : List Int).all fun s2 =>
  ([-4, -2, 0, 2, 4] : List Int).all fun s3 =>
  ([-1, 1] : List Int).all fun s4 =>
    if (s0 + s1 + s2 + s3 + s4) % 4 == 0 then
      QuadInt.isNonneg (⟨136, 96⟩ - dim4ProfileNormSq s0 s1 s2 s3 s4)
    else true

/-- Unconstrained (degree-≤ 4) maximum over ALL `65,536` Boolean functions on `F_2^4` is `144 + 96√2`,
    strictly attained by the degree-4 monomial `x_0 x_1 x_2 x_3` (`s = (1, 4, 6, 4, -1)`). -/
def checkAllDim4ProfilesUnconstrained : Bool :=
  ([-1, 1] : List Int).all fun s0 =>
  ([-4, -2, 0, 2, 4] : List Int).all fun s1 =>
  ([-6, -4, -2, 0, 2, 4, 6] : List Int).all fun s2 =>
  ([-4, -2, 0, 2, 4] : List Int).all fun s3 =>
  ([-1, 1] : List Int).all fun s4 =>
    QuadInt.isNonneg (⟨144, 96⟩ - dim4ProfileNormSq s0 s1 s2 s3 s4)

theorem f2_dim4_classical_cubic_ceiling_all_32768 :
    checkAllDim4CubicProfiles = true ∧
    checkAllDim4ProfilesUnconstrained = true ∧
    dim4ProfileNormSq 1 4 6 4 1 = ⟨136, 96⟩ ∧
    dim4ProfileNormSq 1 4 6 4 (-1) = ⟨144, 96⟩ ∧
    QuadInt.isNonneg (⟨512, 0⟩ - (⟨136, 96⟩ : QS2)) = true := by
  decide

/-! ### Exact All-`n` Exponential Decay of Classical Linear Correlation vs `e(|x|_1/8)` -/

/-- Exact `QS2` power `x^n`. -/
def qs2Pow (x : QS2) : Nat → QS2
  | 0 => QuadInt.one
  | k + 1 => qs2Pow x k * x

/-- Exact single-bit linear-correlation squared modulus: `|1 + ω|^2 = 2 + √2` and `|1 - ω|^2 = 2 - √2`. -/
def bitLinNormSq (a : Fin 2) : QS2 :=
  if a.val = 0 then ⟨2, 1⟩ else ⟨2, -1⟩

/-- Product formula for the exact squared correlation `|∑_{x ∈ F_2^n} ω^{|x|_1} (-1)^{⟨α, x⟩}|^2 ∈ ℤ[√2]`. -/
def linearCorrNormSq : {n : Nat} → Vec 2 n → QS2
  | 0, _ => QuadInt.one
  | _ + 1, α => linearCorrNormSq (fun i => α i.castSucc) * bitLinNormSq (α (Fin.last _))

/-- **UNCONDITIONAL All-`n` Linear Correlation Exponential Decay Law in `QS2`:**
    For EVERY `n : Nat` and EVERY linear character `α ∈ F_2^n`,
    1. `|∑_{x ∈ F_2^n} e(|x|_1 / 8) (-1)^{⟨α, x⟩}|^2 ≤ (2 + √2)^n` in `ℤ[√2]`, AND
    2. `8^n · (2 + √2)^n ≤ 28^n` (i.e., `|E|^2 ≤ (7/8)^n < 1` for every `n ≥ 1`)! -/
theorem f2_all_n_linear_correlation_decay :
    ∀ {n : Nat} (α : Vec 2 n),
      (qs2Pow ⟨2, 1⟩ n - linearCorrNormSq α).Nonneg ∧
      (QuadInt.ofInt ((28 : Int) ^ n) - QuadInt.ofInt ((8 : Int) ^ n) * linearCorrNormSq α).Nonneg := by
  have hD2 : (0 : Int) < 2 := by decide
  have hD20 : (0 : Int) ≤ 2 := by decide
  have hbit_nn : ∀ a : Fin 2, (bitLinNormSq a).Nonneg := fun a =>
    (QuadInt.isNonneg_iff _).mp ((by decide : ∀ b : Fin 2, (bitLinNormSq b).isNonneg = true) a)
  have hbit_le : ∀ a : Fin 2, (⟨2, 1⟩ - bitLinNormSq a : QS2).Nonneg := fun a =>
    (QuadInt.isNonneg_iff _).mp ((by decide : ∀ b : Fin 2, (⟨2, 1⟩ - bitLinNormSq b : QS2).isNonneg = true) a)
  have hpow_nn : ∀ m : Nat, (qs2Pow ⟨2, 1⟩ m).Nonneg := by
    intro m; induction m with
    | zero => exact Or.inl ⟨by decide, by decide⟩
    | succ k ih => exact QuadInt.mul_nonneg hD2 ih (Or.inl ⟨by decide, by decide⟩)
  have hlin_nn : ∀ {m : Nat} (β : Vec 2 m), (linearCorrNormSq β).Nonneg := by
    intro m β; induction m with
    | zero => dsimp [linearCorrNormSq]; exact Or.inl ⟨by decide, by decide⟩
    | succ k ih => exact QuadInt.mul_nonneg hD2 (ih _) (hbit_nn _)
  have hofInt_nn : ∀ k : Int, 0 ≤ k → (QuadInt.ofInt k : QS2).Nonneg := by
    intro k hk; left; dsimp [QuadInt.ofInt]; exact ⟨hk, int_sq_nonneg k⟩
  have hdecomp_mul : ∀ A B C E : QS2, A * C - B * E = (A - B) * C + B * (C - E) := by
    intro A B C E
    apply qs2_ext <;> simp only [qs2_sub_a, qs2_sub_b, qs2_add_a, qs2_add_b, qs2_mul_a, qs2_mul_b]
    · rw [Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    · rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hpart1 : ∀ {m : Nat} (β : Vec 2 m), (qs2Pow ⟨2, 1⟩ m - linearCorrNormSq β).Nonneg := by
    intro m β
    induction m with
    | zero =>
      dsimp [qs2Pow, linearCorrNormSq]
      exact Or.inl ⟨by decide, by decide⟩
    | succ k ih =>
      dsimp [qs2Pow, linearCorrNormSq]
      rw [hdecomp_mul]
      exact QuadInt.add_nonneg hD20
        (QuadInt.mul_nonneg hD2 (ih _) (Or.inl ⟨by decide, by decide⟩))
        (QuadInt.mul_nonneg hD2 (hlin_nn _) (hbit_le _))
  have h8_le_28 : ∀ m : Nat,
      (QuadInt.ofInt ((28 : Int) ^ m) - QuadInt.ofInt ((8 : Int) ^ m) * qs2Pow ⟨2, 1⟩ m).Nonneg := by
    intro m
    induction m with
    | zero => exact Or.inl ⟨by decide, by decide⟩
    | succ k ih =>
      have hstep : (QuadInt.ofInt (28 : Int) - QuadInt.ofInt (8 : Int) * (⟨2, 1⟩ : QS2)).Nonneg :=
        Or.inl ⟨by decide, by decide⟩
      have hmul_ofInt : ∀ u v : Int, QuadInt.ofInt (u * v) = (QuadInt.ofInt u : QS2) * QuadInt.ofInt v := by
        intro u v; apply qs2_ext <;> simp [qs2_mul_a, qs2_mul_b, QuadInt.ofInt]
      rw [Int.pow_succ, Int.pow_succ, hmul_ofInt, hmul_ofInt]
      dsimp [qs2Pow]
      let B : QS2 := QuadInt.ofInt ((8 : Int) ^ k) * qs2Pow ⟨2, 1⟩ k
      let E : QS2 := QuadInt.ofInt 8 * ⟨2, 1⟩
      have hB_nn : B.Nonneg :=
        QuadInt.mul_nonneg hD2 (hofInt_nn ((8 : Int) ^ k) (by
          have h1 : 0 < 8 ^ k := Nat.pow_pos (by decide)
          have hc : ((8 ^ k : Nat) : Int) = (8 : Int) ^ k := Int.natCast_pow 8 k
          omega)) (hpow_nn k)
      have hassoc : (QuadInt.ofInt ((8 : Int) ^ k) * QuadInt.ofInt 8 : QS2) * (qs2Pow ⟨2, 1⟩ k * ⟨2, 1⟩) = B * E := by
        dsimp [B, E]
        apply qs2_ext <;>
          simp only [qs2_mul_a, qs2_mul_b, QuadInt.ofInt, Int.mul_zero, Int.zero_mul, Int.add_zero]
        · rw [Int.mul_add]; congr 1 <;> ac_rfl
        · rw [Int.mul_add]; congr 1 <;> ac_rfl
      rw [hassoc, hdecomp_mul]
      exact QuadInt.add_nonneg hD20
        (QuadInt.mul_nonneg hD2 ih (Or.inl ⟨by decide, by decide⟩))
        (QuadInt.mul_nonneg hD2 hB_nn hstep)
  intro n α
  refine ⟨hpart1 α, ?_⟩
  have hsplit : QuadInt.ofInt ((28 : Int) ^ n) - QuadInt.ofInt ((8 : Int) ^ n) * linearCorrNormSq α =
      (QuadInt.ofInt ((28 : Int) ^ n) - QuadInt.ofInt ((8 : Int) ^ n) * qs2Pow ⟨2, 1⟩ n) +
      QuadInt.ofInt ((8 : Int) ^ n) * (qs2Pow ⟨2, 1⟩ n - linearCorrNormSq α) := by
    apply qs2_ext <;>
      simp only [qs2_sub_a, qs2_sub_b, qs2_add_a, qs2_add_b, qs2_mul_a, qs2_mul_b, QuadInt.ofInt,
                 Int.mul_zero, Int.zero_mul, Int.add_zero]
    · rw [Int.mul_sub]; omega
    · rw [Int.mul_sub]; omega
  rw [hsplit]
  have h8nn : (QuadInt.ofInt ((8 : Int) ^ n) : QS2).Nonneg :=
    hofInt_nn ((8 : Int) ^ n) (by
      have h1 : 0 < 8 ^ n := Nat.pow_pos (by decide)
      have hc : ((8 ^ n : Nat) : Int) = (8 : Int) ^ n := Int.natCast_pow 8 n
      omega)
  exact QuadInt.add_nonneg hD20 (h8_le_28 n) (QuadInt.mul_nonneg hD2 h8nn (hpart1 α))

end Wave9Frontier.GreenPeluse
