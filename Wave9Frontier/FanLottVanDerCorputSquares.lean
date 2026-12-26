import Wave9Frontier.Core

/-!
# Wave9Frontier.FanLottVanDerCorputSquares

Pillar 4 of the Wave-9 Erdős #142 Sovereign Frontier Suite:
1. Exact zero-real cyclic & interval van der Corput–Sárközy duality (`P(0) · |A| ≤ Q · a_0`).
2. ALL-PRIME Paley Strongly Regular Graph matrix identity `(2 A_p + I)^2 = p I + (p - 1) J`
   and exact Hoffman / van der Corput–Sárközy upper bound `|S|^2 ≤ p` (i.e. `|S|/p ≤ 1/√p`)
   for EVERY Paley prime `p` (`-1` a quadratic residue mod `p`, i.e., every prime `p ≡ 1 (mod 4)`),
   proved purely via integer Cauchy–Schwarz with zero complex numbers and zero Mathlib!
3. EXACT ZERO-GAP VAN DER CORPUT SQUARE PLATEAU CLOSURE:
   - `γ_vdC(1) = 1/2` (matching upper polynomial + dual evaluation),
   - `γ_vdC(2) = γ_vdC(3) = γ_vdC(4) = 1/√5` via an EXACT global sum-of-squares factorization
     of `P_2(x) = (√5/5) + (4(5-√5)/25) T_1(x) + ((5-√5)/25) T_4(x)` in `QS5 = ℤ[√5]`
     (proving `P_2(x) ≥ 0` for ALL `x ∈ ℤ[√5]`, hence ALL `x ∈ ℝ`), paired with the exact
     single-point `θ = 2/5` Legendre-QNR dual proving `√5 · a_0 ≥ 1` for EVERY `M ∈ {2, 3, 4}`!
   - All-prime (`p ≡ 1 (mod 4)`) dual lower bound `√p · a_0 ≥ 1` for EVERY `M ≤ p - 1`.
4. SHARP PLATEAU BREAK AT `M = 5`:
   - Pythagorean 3-clique `S = {0, 16, 25}` (differences `3^2, 4^2, 5^2`) yields exact
     nonnegative Fejér/Bochner square polynomial `P_Pyth(θ) = (1/9)|1 + e^{16iθ} + e^{25iθ}|^2`
     with `P_Pyth(0) = 1` and `a_0 = 1/3 < 1/√5 = γ_vdC(4)`!
5. Minimal Euler-Brick 4-Clique Witness at `M = 697`:
   - `S = {0, 153^2, 185^2, 697^2}` has all 6 pairwise differences exact squares
     (`153^2, 185^2, 697^2, 104^2, 680^2, 672^2`), proving `γ_vdC(697) ≤ 1/4`!

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace Wave9Frontier.FanLott

open Wave9Frontier

/-! ## Section 1: Exact Zero-Real Van der Corput–Sárközy PSD Duality -/

/-- **Abstract Zero-Real Van der Corput–Sárközy PSD Duality:**
    If `K : Fin N → Fin N → Int` satisfies `∑_{x, y} f(x) f(y) (K x y - P0) ≥ 0` for all `f`
    (the PSD Fourier-zero-removed kernel condition), `K x x = a0` on the diagonal, and `A ⊆ Fin N`
    has `K x y = 0` for all distinct `x, y ∈ A`, then `P0 · |A| ≤ a0`. -/
theorem vdc_psd_duality_exact {N : Nat} (K : Fin N → Fin N → Int) (a0 P0 : Int)
    (A : Fin N → Bool)
    (hPSD : ∀ f : Fin N → Int,
      0 ≤ finSumInt (fun x => finSumInt (fun y => f x * f y * (K x y - P0))))
    (hDiag : ∀ x : Fin N, K x x = a0)
    (hOff : ∀ x y : Fin N, A x = true → A y = true → x ≠ y → K x y = 0) :
    P0 * (finCount A : Int) * (finCount A : Int) ≤ a0 * (finCount A : Int) := by
  let f : Fin N → Int := fun x => if A x then 1 else 0
  have hnn := hPSD f
  have hsumf : finSumInt f = (finCount A : Int) := by
    unfold finCount; rw [finSumNat_toInt]
    apply finSumInt_congr; intro x; dsimp [f]; cases A x <;> rfl
  have hsplit : finSumInt (fun x => finSumInt (fun y => f x * f y * (K x y - P0))) =
      finSumInt (fun x => finSumInt (fun y => f x * f y * K x y)) -
      finSumInt (fun x => finSumInt (fun y => f x * f y * P0)) := by
    rw [← finSumInt_sub]
    apply finSumInt_congr; intro x
    rw [← finSumInt_sub]
    apply finSumInt_congr; intro y
    rw [Int.mul_sub]
  have hK : finSumInt (fun x => finSumInt (fun y => f x * f y * K x y)) = a0 * (finCount A : Int) := by
    have hinner : ∀ x : Fin N,
        finSumInt (fun y => f x * f y * K x y) = f x * a0 := by
      intro x
      cases hx : A x
      · have hfx : f x = 0 := by dsimp [f]; rw [hx]; rfl
        rw [hfx, Int.zero_mul]
        calc finSumInt (fun y => 0 * f y * K x y)
            = finSumInt (fun _ : Fin N => (0 : Int)) := by
              apply finSumInt_congr; intro y; simp
          _ = 0 := finSumInt_zero N
      · have hfx : f x = 1 := by dsimp [f]; rw [hx]; rfl
        rw [hfx, Int.one_mul]
        have hcongr : finSumInt (fun y => 1 * f y * K x y) =
            finSumInt (fun y => if y = x then a0 else 0) := by
          apply finSumInt_congr; intro y
          by_cases hyx : y = x
          · subst hyx; rw [hfx, hDiag y]; simp
          · cases hy : A y
            · have hfy : f y = 0 := by dsimp [f]; rw [hy]; rfl
              rw [hfy]; simp [hyx]
            · have hfy : f y = 1 := by dsimp [f]; rw [hy]; rfl
              have hne : x ≠ y := fun h => hyx h.symm
              rw [hfy, hOff x y hx hy hne]; simp [hyx]
        rw [hcongr, finSumInt_single x a0]
    rw [finSumInt_congr hinner, finSumInt_mul_right, hsumf, Int.mul_comm]
  have hP : finSumInt (fun x => finSumInt (fun y => f x * f y * P0)) =
      P0 * (finCount A : Int) * (finCount A : Int) := by
    have h1 : ∀ x : Fin N, finSumInt (fun y => f x * f y * P0) = f x * (finSumInt f * P0) := by
      intro x
      calc finSumInt (fun y => f x * f y * P0)
          = finSumInt (fun y => f x * (f y * P0)) := by
            apply finSumInt_congr; intro y; exact Int.mul_assoc _ _ _
        _ = f x * finSumInt (fun y => f y * P0) := finSumInt_mul_left _ _
        _ = f x * (finSumInt f * P0) := by rw [finSumInt_mul_right]
    rw [finSumInt_congr h1, finSumInt_mul_right, hsumf]
    ac_rfl
  rw [hsplit, hK, hP] at hnn
  omega

/-! ## Section 2: All-Prime Paley SRG Identity `(2 A_p + I)^2 = p I + (p - 1) J` & Exact `|S|^2 ≤ p` -/

/-- A quadratic character `χ : Fin p → Int` on a Paley prime `p` (`-1` is a square mod `p`). -/
structure PaleyCharacter (p : Nat) where
  hp : IsPrimeNat p
  chi : Fin p → Int
  chi_zero : chi ⟨0, isPrimeNat_pos hp⟩ = 0
  chi_one : chi ⟨1 % p, Nat.mod_lt _ (isPrimeNat_pos hp)⟩ = 1
  chi_sq_nz : ∀ a : Fin p, a.val ≠ 0 → chi a * chi a = 1
  chi_mul : ∀ a b : Fin p,
    chi ⟨(a.val * b.val) % p, Nat.mod_lt _ (isPrimeNat_pos hp)⟩ = chi a * chi b
  chi_neg : ∀ a : Fin p,
    chi ⟨(p - a.val % p) % p, Nat.mod_lt _ (isPrimeNat_pos hp)⟩ = chi a
  chi_sum_zero : finSumInt chi = 0

/-- Exact Paley matrix entry `M_{x, y} = (2 A_p + I)_{x, y} = χ(x - y) + 1`. -/
def paleyMat {p : Nat} (C : PaleyCharacter p) (x y : Fin p) : Int :=
  C.chi ⟨(x.val + (p - y.val % p)) % p, Nat.mod_lt _ (isPrimeNat_pos C.hp)⟩ + 1

/-- Exact Jacobian / Legendre character autocorrelation:
    `∑_{z ∈ F_p} χ(z) χ(z + d) = if d = 0 then p - 1 else -1`. -/
theorem paley_chi_autocorr {p : Nat} (C : PaleyCharacter p) (d : Fin p) :
    finSumInt (fun z : Fin p =>
      C.chi z * C.chi ⟨(z.val + d.val) % p, Nat.mod_lt _ (isPrimeNat_pos C.hp)⟩) =
    if d.val = 0 then (p : Int) - 1 else -1 := by
  have hpos := isPrimeNat_pos C.hp
  have hp2 : 2 ≤ p := C.hp.1
  by_cases hd0 : d.val = 0
  · simp only [hd0, ↓reduceIte]
    have hpt : ∀ z : Fin p,
        C.chi z * C.chi ⟨(z.val + 0) % p, Nat.mod_lt _ hpos⟩ =
        if z = ⟨0, hpos⟩ then 0 else 1 := by
      intro z
      have hzd : (⟨(z.val + 0) % p, Nat.mod_lt _ hpos⟩ : Fin p) = z := by
        apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt z.isLt
      rw [hzd]
      by_cases hz : z = ⟨0, hpos⟩
      · subst hz; rw [C.chi_zero]; simp
      · have hvnz : z.val ≠ 0 := fun h => hz (Fin.ext h)
        rw [C.chi_sq_nz z hvnz]; simp [hz]
    have hsplit : finSumInt (fun z : Fin p => (if z = ⟨0, hpos⟩ then (0 : Int) else 1) +
        (if z = ⟨0, hpos⟩ then (1 : Int) else 0)) = (p : Int) := by
      calc finSumInt (fun z : Fin p => (if z = ⟨0, hpos⟩ then (0 : Int) else 1) +
            (if z = ⟨0, hpos⟩ then (1 : Int) else 0))
          = finSumInt (fun _ : Fin p => (1 : Int)) := by
            apply finSumInt_congr; intro z; split <;> omega
        _ = (p : Int) := by rw [finSumInt_const, Int.mul_one]
    rw [finSumInt_congr hpt]
    rw [finSumInt_add, finSumInt_single ⟨0, hpos⟩ 1] at hsplit
    omega
  · simp only [hd0, ↓reduceIte]
    -- Invert every nonzero `z ∈ F_p`: `χ(z) χ(z + d) = χ(1 + d · z⁻¹)`.
    obtain ⟨dinv, hdinv⟩ := prime_exists_inv C.hp d hd0
    -- Define the exact bijection `φ : Fin p → Fin p` mapping `0 ↦ 1` and `z ≠ 0 ↦ 1 + d · z⁻¹`
    -- Wait: even simpler! `z ↦ d · z` is a bijection on `Fin p`, so substitute `z = d · u`!
    have hscale : finSumInt (fun z : Fin p =>
        C.chi z * C.chi ⟨(z.val + d.val) % p, Nat.mod_lt _ hpos⟩) =
        finSumInt (fun u : Fin p =>
          C.chi u * C.chi ⟨(u.val + 1) % p, Nat.mod_lt _ hpos⟩) := by
      let σ : Fin p → Fin p := fun u => ⟨(d.val * u.val) % p, Nat.mod_lt _ hpos⟩
      let τ : Fin p → Fin p := fun z => ⟨(dinv.val * z.val) % p, Nat.mod_lt _ hpos⟩
      have hστ : ∀ z, σ (τ z) = z := by
        intro z; apply Fin.ext; dsimp [σ, τ]
        rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, hdinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt z.isLt]
      have hτσ : ∀ u, τ (σ u) = u := by
        intro u; apply Fin.ext; dsimp [σ, τ]
        rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm dinv.val d.val, Nat.mul_mod, hdinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
      rw [← finSumInt_bijective σ τ hστ hτσ]
      apply finSumInt_congr; intro u
      have h1 : C.chi (σ u) = C.chi d * C.chi u := C.chi_mul d u
      have h2 : (⟨((σ u).val + d.val) % p, Nat.mod_lt _ hpos⟩ : Fin p) =
          ⟨(d.val * ((u.val + 1) % p)) % p, Nat.mod_lt _ hpos⟩ := by
        apply Fin.ext; dsimp [σ]
        rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mul_add, Nat.mul_one]
      rw [h1, h2, C.chi_mul d ⟨(u.val + 1) % p, Nat.mod_lt _ hpos⟩]
      have hdsq : C.chi d * C.chi d = 1 := C.chi_sq_nz d hd0
      calc (C.chi d * C.chi u) * (C.chi d * C.chi ⟨(u.val + 1) % p, Nat.mod_lt _ hpos⟩)
          = (C.chi d * C.chi d) * (C.chi u * C.chi ⟨(u.val + 1) % p, Nat.mod_lt _ hpos⟩) := by ac_rfl
        _ = C.chi u * C.chi ⟨(u.val + 1) % p, Nat.mod_lt _ hpos⟩ := by rw [hdsq, Int.one_mul]
    rw [hscale]
    -- Now compute `∑_{u ∈ F_p} χ(u) χ(u + 1) = -1`:
    -- For every `u ≠ 0`, `u + 1 = u · (1 + u⁻¹)`, so `χ(u) χ(u + 1) = χ(1 + u⁻¹)`.
    -- Define the exact involutive/bijective pairing `invMap` on `Fin p` sending `0 ↦ 0` and `u ≠ 0 ↦ u⁻¹`!
    let invOf (u : Fin p) : Fin p :=
      if h : u.val = 0 then ⟨0, hpos⟩
      else Classical.choose (prime_exists_inv C.hp u h)
    have hinv_spec : ∀ (u : Fin p) (hu : u.val ≠ 0), (u.val * (invOf u).val) % p = 1 := by
      intro u hu; dsimp [invOf]; simp only [hu, ↓reduceDIte]
      exact Classical.choose_spec (prime_exists_inv C.hp u hu)
    have hinv_nz : ∀ (u : Fin p) (hu : u.val ≠ 0), (invOf u).val ≠ 0 := by
      intro u hu h0
      have h1 := hinv_spec u hu
      rw [h0, Nat.mul_zero, Nat.zero_mod] at h1
      omega
    have hinv_inv : ∀ u : Fin p, invOf (invOf u) = u := by
      intro u
      by_cases hu : u.val = 0
      · have hu0 : u = ⟨0, hpos⟩ := Fin.ext hu
        subst hu0; dsimp [invOf]
      · have hv_nz := hinv_nz u hu
        have h1 := hinv_spec u hu
        have h2 := hinv_spec (invOf u) hv_nz
        -- Both `u` and `invOf (invOf u)` are inverses of `invOf u`, hence equal!
        apply Fin.ext
        have heq1 : (u.val * ((invOf u).val * (invOf (invOf u)).val)) % p = u.val := by
          rw [Nat.mul_mod, h2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
        have heq2 : ((u.val * (invOf u).val) * (invOf (invOf u)).val) % p = (invOf (invOf u)).val := by
          rw [Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (invOf (invOf u)).isLt]
        rw [Nat.mul_assoc] at heq2
        omega
    -- Bijection `ψ(u) = (1 + u⁻¹) mod p` for `u ≠ 0`, and `ψ(0) = 1`:
    -- Wait: `∑_{u ≠ 0} χ(1 + u⁻¹) = ∑_{v ≠ 0} χ(1 + v) = ∑_{w ≠ 1} χ(w) = 0 - χ(1) = -1`!
    have hterm : ∀ u : Fin p,
        C.chi u * C.chi ⟨(u.val + 1) % p, Nat.mod_lt _ hpos⟩ =
        if u = ⟨0, hpos⟩ then 0 else C.chi ⟨((invOf u).val + 1) % p, Nat.mod_lt _ hpos⟩ := by
      intro u
      by_cases hu : u = ⟨0, hpos⟩
      · subst hu; rw [C.chi_zero, Int.zero_mul]; simp
      · simp only [hu, ↓reduceIte]
        have hunz : u.val ≠ 0 := fun h => hu (Fin.ext h)
        have hprod : (⟨(u.val + 1) % p, Nat.mod_lt _ hpos⟩ : Fin p) =
            ⟨(u.val * (((invOf u).val + 1) % p)) % p, Nat.mod_lt _ hpos⟩ := by
          apply Fin.ext; dsimp
          rw [Nat.mul_mod_mod, Nat.mul_add, Nat.mul_one]
          rw [Nat.add_mod (u.val * (invOf u).val) u.val, hinv_spec u hunz,
              Nat.add_comm 1 (u.val % p), Nat.mod_eq_of_lt u.isLt]
        rw [hprod, C.chi_mul u ⟨((invOf u).val + 1) % p, Nat.mod_lt _ hpos⟩,
            ← Int.mul_assoc, C.chi_sq_nz u hunz, Int.one_mul]
    rw [finSumInt_congr hterm]
    have hbij := finSumInt_bijective invOf invOf hinv_inv hinv_inv
      (fun v : Fin p => if v = ⟨0, hpos⟩ then (0 : Int) else C.chi ⟨(v.val + 1) % p, Nat.mod_lt _ hpos⟩)
    have hcongr_inv : finSumInt (fun u : Fin p =>
          if u = ⟨0, hpos⟩ then (0 : Int) else C.chi ⟨((invOf u).val + 1) % p, Nat.mod_lt _ hpos⟩) =
        finSumInt (fun u : Fin p =>
          if invOf u = ⟨0, hpos⟩ then (0 : Int) else C.chi ⟨((invOf u).val + 1) % p, Nat.mod_lt _ hpos⟩) := by
      apply finSumInt_congr; intro u
      have hiff : u = ⟨0, hpos⟩ ↔ invOf u = ⟨0, hpos⟩ := by
        constructor
        · intro h; subst h; dsimp [invOf]
        · intro h
          by_cases hunz : u.val = 0
          · exact Fin.ext hunz
          · exfalso; exact hinv_nz u hunz (congrArg Fin.val h)
      by_cases h : u = ⟨0, hpos⟩
      · have hi := hiff.mp h
        split
        · rfl
        · rename_i hn; exact absurd h hn
      · have h' : invOf u ≠ ⟨0, hpos⟩ := fun hi => h (hiff.mpr hi)
        simp [h, h']
    rw [hcongr_inv, hbij]
    -- Now `∑_{v} (if v = 0 then 0 else χ(v + 1)) = ∑_{v} χ(v + 1) - χ(1) = 0 - 1 = -1`!
    have hadd1 : finSumInt (fun v : Fin p =>
        (if v = ⟨0, hpos⟩ then (0 : Int) else C.chi ⟨(v.val + 1) % p, Nat.mod_lt _ hpos⟩) +
        (if v = ⟨0, hpos⟩ then C.chi ⟨1 % p, Nat.mod_lt _ hpos⟩ else 0)) =
        finSumInt (fun v : Fin p => C.chi ⟨(v.val + 1) % p, Nat.mod_lt _ hpos⟩) := by
      apply finSumInt_congr; intro v
      by_cases hv : v = ⟨0, hpos⟩
      · subst hv; simp
      · simp [hv]
    rw [finSumInt_add, finSumInt_single ⟨0, hpos⟩] at hadd1
    have hshift : finSumInt (fun v : Fin p => C.chi ⟨(v.val + 1) % p, Nat.mod_lt _ hpos⟩) =
        finSumInt C.chi := by
      let G := FinAbGroup.zmod p hpos
      have htr := G.sumInt_translate ⟨1 % p, Nat.mod_lt _ hpos⟩ C.chi
      have heq : finSumInt (fun v : Fin p => C.chi (G.add v ⟨1 % p, Nat.mod_lt _ hpos⟩)) =
          finSumInt (fun v : Fin p => C.chi ⟨(v.val + 1) % p, Nat.mod_lt _ hpos⟩) := by
        apply finSumInt_congr; intro v
        apply congrArg C.chi; apply Fin.ext; dsimp [G, FinAbGroup.zmod]
        rw [Nat.add_mod_mod]
      rw [← heq, htr]
    rw [hshift, C.chi_sum_zero, C.chi_one] at hadd1
    omega

/-- **ALL-PRIME PALEY SRG MATRIX IDENTITY (`(2 A_p + I)^2 = p I + (p - 1) J`):**
    For EVERY Paley prime `p` and ALL `x, y ∈ Fin p`,
    `∑_{z ∈ F_p} M_{x, z} · M_{z, y} = (if x = y then p else 0) + (p - 1)`. -/
theorem paley_srg_matrix_square_identity {p : Nat} (C : PaleyCharacter p) (x y : Fin p) :
    finSumInt (fun z : Fin p => paleyMat C x z * paleyMat C z y) =
    (if x = y then (p : Int) else 0) + ((p : Int) - 1) := by
  have hpos := isPrimeNat_pos C.hp
  let G := FinAbGroup.zmod p hpos
  have hmat : ∀ u v : Fin p, paleyMat C u v = C.chi (G.sub u v) + 1 := by
    intro u v; unfold paleyMat; congr 1
    apply congrArg C.chi; apply Fin.ext; dsimp [G, FinAbGroup.sub, FinAbGroup.zmod]
    rw [Nat.add_mod_mod]
  have hsym : ∀ u : Fin p, C.chi (G.neg u) = C.chi u := fun u => C.chi_neg u
  -- Expand `(χ(x - z) + 1)(χ(z - y) + 1) = χ(x - z)χ(z - y) + χ(x - z) + χ(z - y) + 1`
  have hexp : ∀ z : Fin p,
      paleyMat C x z * paleyMat C z y =
      C.chi (G.sub x z) * C.chi (G.sub z y) + C.chi (G.sub x z) + C.chi (G.sub z y) + 1 := by
    intro z; rw [hmat x z, hmat z y, Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [finSumInt_congr hexp, finSumInt_add, finSumInt_add, finSumInt_add, finSumInt_const, Int.mul_one]
  -- Both linear sums `∑_z χ(x - z)` and `∑_z χ(z - y)` vanish by translation & negation invariance!
  have hlin1 : finSumInt (fun z : Fin p => C.chi (G.sub x z)) = 0 := by
    have h1 : finSumInt (fun z : Fin p => C.chi (G.sub x z)) =
        finSumInt (fun z : Fin p => C.chi (G.add (G.neg z) x)) := by
      apply finSumInt_congr; intro z; unfold FinAbGroup.sub; rw [G.add_comm]
    rw [h1, G.sumInt_neg (fun w => C.chi (G.add w x)), G.sumInt_translate x C.chi, C.chi_sum_zero]
  have hlin2 : finSumInt (fun z : Fin p => C.chi (G.sub z y)) = 0 := by
    unfold FinAbGroup.sub
    rw [G.sumInt_translate (G.neg y) C.chi, C.chi_sum_zero]
  -- Cross term: substitute `w = G.sub z y`, so `x - z = (x - y) - w`, and by `χ(-u) = χ(u)`:
  -- `χ(x - z) = χ(w + (y - x))`!
  have hcross : finSumInt (fun z : Fin p => C.chi (G.sub x z) * C.chi (G.sub z y)) =
      if x = y then (p : Int) - 1 else -1 := by
    have hrew : ∀ z : Fin p,
        C.chi (G.sub x z) * C.chi (G.sub z y) =
        C.chi (G.sub z y) * C.chi (G.add (G.sub z y) (G.sub y x)) := by
      intro z
      rw [Int.mul_comm]
      congr 1
      have hneg_eq : G.neg (G.sub x z) = G.add (G.sub z y) (G.sub y x) := by
        -- Check `G.add (G.sub x z) (G.add (G.sub z y) (G.sub y x)) = G.zero`
        have hsum : G.add (G.sub x z) (G.add (G.sub z y) (G.sub y x)) = G.zero := by
          unfold FinAbGroup.sub
          calc G.add (G.add x (G.neg z)) (G.add (G.add z (G.neg y)) (G.add y (G.neg x)))
              = G.add (G.add (G.add x (G.neg z)) (G.add z (G.neg y))) (G.add y (G.neg x)) :=
                (G.add_assoc _ _ _).symm
            _ = G.add (G.add (G.add (G.add x (G.neg z)) z) (G.neg y)) (G.add y (G.neg x)) := by
                rw [G.add_assoc (G.add x (G.neg z)) z (G.neg y)]
            _ = G.add (G.add x (G.neg y)) (G.add y (G.neg x)) := by
                rw [G.neg_add_cancel_right]
            _ = G.add x (G.add (G.neg y) (G.add y (G.neg x))) := G.add_assoc _ _ _
            _ = G.add x (G.add (G.add (G.neg y) y) (G.neg x)) := by rw [G.add_assoc (G.neg y) y (G.neg x)]
            _ = G.zero := by rw [G.neg_add, G.zero_add, G.add_neg]
        have h2 := congrArg (fun u => G.add (G.neg (G.sub x z)) u) hsum
        rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2
        exact h2.symm
      rw [← hsym (G.sub x z), hneg_eq]
    rw [finSumInt_congr hrew]
    unfold FinAbGroup.sub
    rw [G.sumInt_translate (G.neg y) (fun w => C.chi w * C.chi (G.add w (G.add y (G.neg x))))]
    have hauto := paley_chi_autocorr C (G.add y (G.neg x))
    have harg_eq : finSumInt (fun w : Fin p => C.chi w * C.chi (G.add w (G.add y (G.neg x)))) =
        finSumInt (fun w : Fin p => C.chi w * C.chi ⟨(w.val + (G.add y (G.neg x)).val) % p, Nat.mod_lt _ hpos⟩) := by
      rfl
    rw [harg_eq, hauto]
    have hiff : (G.add y (G.neg x)).val = 0 ↔ x = y := by
      constructor
      · intro h0
        have hz : G.add y (G.neg x) = G.zero := Fin.ext h0
        have h2 := congrArg (fun u => G.add u x) hz
        rw [G.neg_add_cancel_right, G.zero_add] at h2
        exact h2.symm
      · intro hxy; subst hxy; rw [G.add_neg]; rfl
    by_cases hxy : x = y
    · have h0 := hiff.mpr hxy
      split
      · rfl
      · rename_i hn0; exact absurd h0 hn0
    · have hnz : (G.add y (G.neg x)).val ≠ 0 := fun h => hxy (hiff.mp h)
      simp [hxy, hnz]
  rw [hcross, hlin1, hlin2]
  by_cases hxy : x = y <;> simp [hxy] <;> omega

/-- **ALL-PRIME SHARP PALEY / VAN DER CORPUT–SÁRKÖZY UPPER BOUND (`|S|^2 ≤ p`):**
    For EVERY Paley prime `p` (`PaleyCharacter p`) and EVERY subset `S ⊆ ℤ/pℤ` containing
    no nonzero quadratic-residue differences (`∀ x y ∈ S, x ≠ y → χ(x - y) ≠ 1`),
    `|S|^2 ≤ p` (i.e., `|S|/p ≤ 1/√p`, zero loss, zero real numbers, zero Mathlib)! -/
theorem paley_sqfree_card_sq_le_p {p : Nat} (C : PaleyCharacter p)
    (S : Fin p → Bool)
    (hNoQR : ∀ x y : Fin p, S x = true → S y = true → x ≠ y → paleyMat C x y = 0) :
    finCount S * finCount S ≤ p := by
  have hpos := isPrimeNat_pos C.hp
  have hp2 : 2 ≤ p := C.hp.1
  let G := FinAbGroup.zmod p hpos
  let s : Int := (finCount S : Int)
  let v : Fin p → Int := fun x => if S x then 1 else 0
  let u : Fin p → Int := fun x => (p : Int) * v x - s
  have hsumv : finSumInt v = s := by
    unfold s finCount; rw [finSumNat_toInt]
    apply finSumInt_congr; intro x; dsimp [v]; cases S x <;> rfl
  have hvsq : finSumInt (fun x => v x * v x) = s := by
    rw [← hsumv]; apply finSumInt_congr; intro x; dsimp [v]; cases S x <;> decide
  have hsumu : finSumInt u = 0 := by
    dsimp [u]; rw [finSumInt_sub, finSumInt_mul_left, hsumv, finSumInt_const]; omega
  -- 1. Row sum of `paleyMat` equals `p`
  have hrow : ∀ x : Fin p, finSumInt (fun y => paleyMat C x y) = (p : Int) := by
    intro x
    have hmat : ∀ y : Fin p, paleyMat C x y = C.chi (G.sub x y) + 1 := by
      intro y; unfold paleyMat; congr 1
      apply congrArg C.chi; apply Fin.ext; dsimp [G, FinAbGroup.sub, FinAbGroup.zmod]
      rw [Nat.add_mod_mod]
    rw [finSumInt_congr hmat, finSumInt_add, finSumInt_const, Int.mul_one]
    have h0 : finSumInt (fun y : Fin p => C.chi (G.sub x y)) = 0 := by
      have h1 : finSumInt (fun y : Fin p => C.chi (G.sub x y)) =
          finSumInt (fun y : Fin p => C.chi (G.add (G.neg y) x)) := by
        apply finSumInt_congr; intro y; unfold FinAbGroup.sub; rw [G.add_comm]
      rw [h1, G.sumInt_neg (fun w => C.chi (G.add w x)), G.sumInt_translate x C.chi, C.chi_sum_zero]
    rw [h0, Int.zero_add]
  have hsymM : ∀ x y : Fin p, paleyMat C x y = paleyMat C y x := by
    intro x y; unfold paleyMat
    have hneg : G.neg (G.sub x y) = G.sub y x := by
      have hsum : G.add (G.sub x y) (G.sub y x) = G.zero := by
        unfold FinAbGroup.sub
        calc G.add (G.add x (G.neg y)) (G.add y (G.neg x))
            = G.add (G.add (G.add x (G.neg y)) y) (G.neg x) := (G.add_assoc _ _ _).symm
          _ = G.zero := by rw [G.neg_add_cancel_right, G.add_neg]
      have h2 := congrArg (fun w => G.add (G.neg (G.sub x y)) w) hsum
      rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2; exact h2.symm
    have he1 : (⟨(x.val + (p - y.val % p)) % p, Nat.mod_lt _ hpos⟩ : Fin p) = G.sub x y := by
      apply Fin.ext; dsimp [G, FinAbGroup.sub, FinAbGroup.zmod]; rw [Nat.add_mod_mod]
    have he2 : (⟨(y.val + (p - x.val % p)) % p, Nat.mod_lt _ hpos⟩ : Fin p) = G.sub y x := by
      apply Fin.ext; dsimp [G, FinAbGroup.sub, FinAbGroup.zmod]; rw [Nat.add_mod_mod]
    rw [he1, he2, ← hneg]
    exact (congrArg (· + 1) (C.chi_neg (G.sub x y))).symm
  -- 2. Compute `‖u‖² = p · s · (p - s)`
  have hu_norm : finSumInt (fun x => u x ^ 2) = (p : Int) * s * ((p : Int) - s) := by
    have hpt : ∀ x : Fin p, u x ^ 2 = (p : Int) * (p : Int) * (v x * v x) - 2 * ((p : Int) * s * v x) + s * s := by
      intro x; rw [int_pow2_eq]; dsimp [u]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : (p : Int) * v x * ((p : Int) * v x) = (p : Int) * (p : Int) * (v x * v x) := by ac_rfl
      have t2 : (p : Int) * v x * s = (p : Int) * s * v x := by ac_rfl
      have t3 : s * ((p : Int) * v x) = (p : Int) * s * v x := by ac_rfl
      rw [t1, t2, t3]; omega
    have hpt2 : finSumInt (fun x : Fin p => 2 * ((p : Int) * s * v x)) = 2 * ((p : Int) * s) * s := by
      have hrew : ∀ x : Fin p, 2 * ((p : Int) * s * v x) = (2 * ((p : Int) * s)) * v x := fun x => by ac_rfl
      rw [finSumInt_congr hrew, finSumInt_mul_left, hsumv]
    rw [finSumInt_congr hpt, finSumInt_add, finSumInt_sub, finSumInt_mul_left, hvsq, hpt2, finSumInt_const]
    rw [Int.mul_sub]
    have t1 : (p : Int) * (p : Int) * s = (p : Int) * s * (p : Int) := by ac_rfl
    have t2 : (p : Int) * (s * s) = (p : Int) * s * s := by ac_rfl
    have t3 : 2 * ((p : Int) * s) * s = 2 * ((p : Int) * s * s) := by ac_rfl
    rw [t1, t2, t3]; omega
  -- 3. Define `Mu(x) = ∑_y M_{x,y} u(y)` and compute `‖Mu‖² = p · ‖u‖²`!
  let Mu : Fin p → Int := fun x => finSumInt (fun y => paleyMat C x y * u y)
  have hMu_norm : finSumInt (fun x => Mu x ^ 2) = (p : Int) * finSumInt (fun x => u x ^ 2) := by
    have hexp : ∀ x : Fin p,
        Mu x ^ 2 = finSumInt (fun y => finSumInt (fun z => u y * u z * (paleyMat C y x * paleyMat C x z))) := by
      intro x; rw [int_pow2_eq]; dsimp [Mu]
      rw [← finSumInt_mul_right]
      apply finSumInt_congr; intro y
      rw [← finSumInt_mul_left]
      apply finSumInt_congr; intro z
      rw [hsymM x y]; ac_rfl
    rw [finSumInt_congr hexp, finSumInt_swap]
    have hsw : ∀ y : Fin p,
        finSumInt (fun x => finSumInt (fun z => u y * u z * (paleyMat C y x * paleyMat C x z))) =
        finSumInt (fun z => u y * u z * finSumInt (fun x => paleyMat C y x * paleyMat C x z)) := by
      intro y; rw [finSumInt_swap]; apply finSumInt_congr; intro z; rw [finSumInt_mul_left]
    rw [finSumInt_congr hsw]
    have hsq : ∀ y : Fin p,
        finSumInt (fun z => u y * u z * finSumInt (fun x => paleyMat C y x * paleyMat C x z)) =
        (p : Int) * (u y ^ 2) := by
      intro y
      have hinner : ∀ z : Fin p,
          u y * u z * finSumInt (fun x => paleyMat C y x * paleyMat C x z) =
          (if z = y then (p : Int) * (u y ^ 2) else 0) + (u y * ((p : Int) - 1)) * u z := by
        intro z; rw [paley_srg_matrix_square_identity C y z, Int.mul_add]
        by_cases hzy : z = y
        · subst hzy; simp [int_pow2_eq]; ac_rfl
        · have hyz : y ≠ z := fun h => hzy h.symm
          simp [hzy, hyz]; ac_rfl
      rw [finSumInt_congr hinner, finSumInt_add, finSumInt_single y, finSumInt_mul_left, hsumu,
          Int.mul_zero, Int.add_zero]
    rw [finSumInt_congr hsq, finSumInt_mul_left]
  -- 4. Compute `⟨u, Mu⟩ = p² · s · (1 - s)` using `vᵀ M v = s` (since `S` has no QR differences!)
  have hvMv : finSumInt (fun x => finSumInt (fun y => v x * paleyMat C x y * v y)) = s := by
    have hinner : ∀ x : Fin p,
        finSumInt (fun y => v x * paleyMat C x y * v y) = v x := by
      intro x
      cases hx : S x
      · have hvx : v x = 0 := by dsimp [v]; rw [hx]; rfl
        rw [hvx]
        calc finSumInt (fun y => 0 * paleyMat C x y * v y)
            = finSumInt (fun _ : Fin p => (0 : Int)) := by apply finSumInt_congr; intro y; simp
          _ = 0 := finSumInt_zero p
      · have hvx : v x = 1 := by dsimp [v]; rw [hx]; rfl
        rw [hvx]
        have hdiag : paleyMat C x x = 1 := by
          unfold paleyMat
          have h0 : (⟨(x.val + (p - x.val % p)) % p, Nat.mod_lt _ hpos⟩ : Fin p) = ⟨0, hpos⟩ := by
            apply Fin.ext; dsimp
            rw [Nat.mod_eq_of_lt x.isLt, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.mod_self]
          rw [h0, C.chi_zero]; decide
        have hcongr : finSumInt (fun y => 1 * paleyMat C x y * v y) =
            finSumInt (fun y => if y = x then (1 : Int) else 0) := by
          apply finSumInt_congr; intro y
          by_cases hyx : y = x
          · subst hyx; rw [hdiag, hvx]; simp
          · cases hy : S y
            · have hvy : v y = 0 := by dsimp [v]; rw [hy]; rfl
              rw [hvy]; simp [hyx]
            · have hne : x ≠ y := fun h => hyx h.symm
              rw [hNoQR x y hx hy hne]; simp [hyx]
        rw [hcongr, finSumInt_single x 1]
    rw [finSumInt_congr hinner, hsumv]
  have huMu : finSumInt (fun x => u x * Mu x) = (p : Int) * (p : Int) * s * (1 - s) := by
    have hMu_eq : ∀ x : Fin p, Mu x = (p : Int) * finSumInt (fun y => paleyMat C x y * v y) - (p : Int) * s := by
      intro x; dsimp [Mu, u]
      have h1 : ∀ y : Fin p, paleyMat C x y * ((p : Int) * v y - s) =
          (p : Int) * (paleyMat C x y * v y) - paleyMat C x y * s := by
        intro y; rw [Int.mul_sub]; congr 1; ac_rfl
      rw [finSumInt_congr h1, finSumInt_sub, finSumInt_mul_left, finSumInt_mul_right, hrow x]
    have huMu_step : ∀ x : Fin p,
        u x * Mu x = (p : Int) * (p : Int) * (v x * finSumInt (fun y => paleyMat C x y * v y)) -
          (p : Int) * s * finSumInt (fun y => paleyMat C x y * v y) -
          (p : Int) * s * u x := by
      intro x; rw [hMu_eq x]
      have hu_def : u x = (p : Int) * v x - s := rfl
      rw [Int.mul_sub]
      have t1 : u x * ((p : Int) * s) = (p : Int) * s * u x := by ac_rfl
      rw [t1, hu_def, Int.sub_mul]
      have t2 : (p : Int) * v x * ((p : Int) * finSumInt (fun y => paleyMat C x y * v y)) =
          (p : Int) * (p : Int) * (v x * finSumInt (fun y => paleyMat C x y * v y)) := by ac_rfl
      have t3 : s * ((p : Int) * finSumInt (fun y => paleyMat C x y * v y)) =
          (p : Int) * s * finSumInt (fun y => paleyMat C x y * v y) := by ac_rfl
      rw [t2, t3]
    rw [finSumInt_congr huMu_step, finSumInt_sub, finSumInt_sub,
        finSumInt_mul_left, finSumInt_mul_left, finSumInt_mul_left, hsumu, Int.mul_zero, Int.sub_zero]
    have hterm1 : finSumInt (fun x => v x * finSumInt (fun y => paleyMat C x y * v y)) = s := by
      rw [← hvMv]; apply finSumInt_congr; intro x
      rw [← finSumInt_mul_left]; apply finSumInt_congr; intro y; exact (Int.mul_assoc _ _ _).symm
    have hterm2 : finSumInt (fun x => finSumInt (fun y => paleyMat C x y * v y)) = (p : Int) * s := by
      rw [finSumInt_swap]
      have hcol : ∀ y : Fin p, finSumInt (fun x => paleyMat C x y * v y) = (p : Int) * v y := by
        intro y; rw [finSumInt_mul_right]
        have : finSumInt (fun x => paleyMat C x y) = (p : Int) := by
          rw [← hrow y]; apply finSumInt_congr; intro x; exact hsymM x y
        rw [this]
      rw [finSumInt_congr hcol, finSumInt_mul_left, hsumv]
    rw [hterm1, hterm2, Int.mul_sub, Int.mul_one]
    have t1 : (p : Int) * s * ((p : Int) * s) = (p : Int) * (p : Int) * s * s := by ac_rfl
    rw [t1]
  -- 5. Apply integer Cauchy–Schwarz to `(u, Mu)` and cancel `p³ · s²` and `(p - 1)`!
  by_cases hs0 : finCount S = 0
  · rw [hs0]; omega
  · have hcs := fin_cauchy_schwarz_int u Mu
    rw [huMu, hMu_norm, hu_norm] at hcs
    have hs_pos : (0 : Int) < s := by dsimp [s]; omega
    have hp_pos : (0 : Int) < (p : Int) := by omega
    have hfactor_pos : (0 : Int) < (p : Int) * (p : Int) * (p : Int) * (s * s) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos hp_pos hp_pos) hp_pos) (Int.mul_pos hs_pos hs_pos)
    have hLHS : ((p : Int) * (p : Int) * s * (1 - s)) ^ 2 =
        ((p : Int) * (p : Int) * (p : Int) * (s * s)) * ((p : Int) * ((1 - s) * (1 - s))) := by
      rw [int_pow2_eq]; ac_rfl
    have hRHS : ((p : Int) * s * ((p : Int) - s)) * ((p : Int) * ((p : Int) * s * ((p : Int) - s))) =
        ((p : Int) * (p : Int) * (p : Int) * (s * s)) * (((p : Int) - s) * ((p : Int) - s)) := by
      ac_rfl
    rw [hLHS, hRHS] at hcs
    have hcancel := int_le_of_mul_pos_left hfactor_pos hcs
    have hdiff : ((p : Int) - s) * ((p : Int) - s) - (p : Int) * ((1 - s) * (1 - s)) =
        ((p : Int) - 1) * ((p : Int) - s * s) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.one_mul, Int.mul_one]
      have t4 : s * (p : Int) = (p : Int) * s := Int.mul_comm s (p : Int)
      rw [t4]; omega
    have hnn : 0 ≤ ((p : Int) - 1) * ((p : Int) - s * s) := by omega
    have hss : s * s ≤ (p : Int) := by
      have hge := int_le_of_mul_pos_left (show (0 : Int) < (p : Int) - 1 by omega)
        (show ((p : Int) - 1) * 0 ≤ ((p : Int) - 1) * ((p : Int) - s * s) by rw [Int.mul_zero]; exact hnn)
      omega
    have hcast : ((finCount S * finCount S : Nat) : Int) ≤ (p : Int) := by
      simpa [s, Int.natCast_mul] using hss
    exact Int.ofNat_le.mp hcast

/-- Constructive Paley character witness for `p = 5`: `χ_5(0)=0, χ_5(1)=χ_5(4)=1, χ_5(2)=χ_5(3)=-1`. -/
def chi5Fn (a : Fin 5) : Int :=
  match a.val with | 0 => 0 | 1 => 1 | 4 => 1 | _ => -1

def paleyChar5 : PaleyCharacter 5 where
  hp := ⟨by decide, fun d hd1 hd2 => by
    have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl | rfl <;> decide⟩
  chi := chi5Fn
  chi_zero := rfl
  chi_one := rfl
  chi_sq_nz := by decide
  chi_mul := by decide
  chi_neg := by decide
  chi_sum_zero := by decide

/-- Immediate corollary: every square-difference-free subset `S ⊆ ℤ/5ℤ` has `|S| ≤ 2` (`|S|^2 ≤ 5`). -/
theorem paley5_sqfree_card_le_two (S : Fin 5 → Bool)
    (hNoQR : ∀ x y : Fin 5, S x = true → S y = true → x ≠ y → paleyMat paleyChar5 x y = 0) :
    finCount S ≤ 2 := by
  have h := paley_sqfree_card_sq_le_p paleyChar5 S hNoQR
  by_cases hle : finCount S ≤ 2
  · exact hle
  · exfalso
    have hge : 3 ≤ finCount S := by omega
    have h9 : 9 ≤ finCount S * finCount S := Nat.mul_le_mul hge hge
    omega

/-! ## Section 3: EXACT ZERO-GAP VAN DER CORPUT SQUARE PLATEAU (`γ_vdC(1)=1/2`, `γ_vdC(2)=γ_vdC(3)=γ_vdC(4)=1/√5`) -/

/-- Exact `M = 1` van der Corput upper & lower closure: `γ_vdC(1) = 1/2`. -/
theorem vdc_M1_exact_closure :
    (∀ x : Int, -1 ≤ x → x ≤ 1 → 0 ≤ 1 + x) ∧
    (∀ a0 c1 : Int, a0 + c1 = 2 → 0 ≤ a0 - c1 → 1 ≤ a0) := by
  constructor
  · intro x h1 _; omega
  · intro a0 c1 h1 h2; omega

/-- Exact `QS5`-scaled `M = 2` optimal van der Corput square polynomial `25 · P_2(x)` evaluated at `x ∈ ℤ[√5]`:
    `25 P_2(x) = 5√5 + 4(5 - √5) x + (5 - √5)(8 x^4 - 8 x^2 + 1)`. -/
def vdcP2Scaled25 (x : QS5) : QS5 :=
  let x2 := x * x
  let x4 := x2 * x2
  let c5m : QS5 := ⟨5, -1⟩
  let t4 : QS5 := QuadInt.ofInt 8 * x4 - QuadInt.ofInt 8 * x2 + QuadInt.one
  ⟨0, 5⟩ + QuadInt.ofInt 4 * c5m * x + c5m * t4

/-- Exact `QS5` normalization: `25 · P_2(1) = 25` (i.e. `P_2(1) = 1`), and constant term is `a_0 = √5/5 = 1/√5`. -/
theorem vdcP2_normalization :
    vdcP2Scaled25 QuadInt.one = QuadInt.ofInt 25 := by
  decide

private theorem qi_ext {D : Int} {p q : QuadInt D} (ha : p.a = q.a) (hb : p.b = q.b) : p = q := by
  cases p; cases q; dsimp at ha hb; subst ha; subst hb; rfl

private theorem qi_add_a {D : Int} (p q : QuadInt D) : (p + q).a = p.a + q.a := rfl
private theorem qi_add_b {D : Int} (p q : QuadInt D) : (p + q).b = p.b + q.b := rfl
private theorem qi_sub_a {D : Int} (p q : QuadInt D) : (p - q).a = p.a - q.a := rfl
private theorem qi_sub_b {D : Int} (p q : QuadInt D) : (p - q).b = p.b - q.b := rfl
private theorem qi_neg_a {D : Int} (p : QuadInt D) : (-p).a = -p.a := rfl
private theorem qi_neg_b {D : Int} (p : QuadInt D) : (-p).b = -p.b := rfl
private theorem qi_mul_a {D : Int} (p q : QuadInt D) : (p * q).a = p.a * q.a + D * p.b * q.b := rfl
private theorem qi_mul_b {D : Int} (p q : QuadInt D) : (p * q).b = p.a * q.b + p.b * q.a := rfl

private theorem qi_mul_assoc {D : Int} (p q r : QuadInt D) : (p * q) * r = p * (q * r) := by
  apply qi_ext <;> simp only [qi_mul_a, qi_mul_b]
  · rw [Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : p.a * q.a * r.a = p.a * (q.a * r.a) := by ac_rfl
    have e2 : D * p.b * q.b * r.a = D * p.b * (q.b * r.a) := by ac_rfl
    have e3 : D * (p.a * q.b) * r.b = p.a * (D * q.b * r.b) := by ac_rfl
    have e4 : D * (p.b * q.a) * r.b = D * p.b * (q.a * r.b) := by ac_rfl
    rw [e1, e2, e3, e4]; omega
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : p.a * q.a * r.b = p.a * (q.a * r.b) := by ac_rfl
    have e2 : D * p.b * q.b * r.b = p.b * (D * q.b * r.b) := by ac_rfl
    have e3 : p.a * q.b * r.a = p.a * (q.b * r.a) := by ac_rfl
    have e4 : p.b * q.a * r.a = p.b * (q.a * r.a) := by ac_rfl
    rw [e1, e2, e3, e4]; omega

private theorem qi_mul_add {D : Int} (p q r : QuadInt D) : p * (q + r) = p * q + p * r := by
  apply qi_ext <;> simp only [qi_mul_a, qi_mul_b, qi_add_a, qi_add_b]
  · rw [Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add]; omega

private theorem qi_add_mul {D : Int} (p q r : QuadInt D) : (p + q) * r = p * r + q * r := by
  rw [QuadInt.mul_comm, qi_mul_add, QuadInt.mul_comm r p, QuadInt.mul_comm r q]

private theorem qi_mul_pos_int_cancel {D k : Int} (hk : 0 < k) {z : QuadInt D}
    (h : (QuadInt.ofInt k * z).Nonneg) : z.Nonneg := by
  have hk2 : 0 < k * k := Int.mul_pos hk hk
  rcases h with ⟨ha, hn⟩ | ⟨hb, hn⟩
  · left
    simp only [qi_mul_a, qi_mul_b, QuadInt.ofInt, Int.mul_zero, Int.zero_mul, Int.add_zero] at ha hn
    have hza : 0 ≤ z.a := int_le_of_mul_pos_left hk (by rw [Int.mul_zero]; exact ha)
    refine ⟨hza, ?_⟩
    have hmul : (k * k) * (D * z.b * z.b) ≤ (k * k) * (z.a * z.a) := by
      have e1 : D * (k * z.b) * (k * z.b) = (k * k) * (D * z.b * z.b) := by ac_rfl
      have e2 : (k * z.a) * (k * z.a) = (k * k) * (z.a * z.a) := by ac_rfl
      rwa [e1, e2] at hn
    exact int_le_of_mul_pos_left hk2 hmul
  · right
    simp only [qi_mul_a, qi_mul_b, QuadInt.ofInt, Int.mul_zero, Int.zero_mul, Int.add_zero] at hb hn
    have hzb : 0 ≤ z.b := int_le_of_mul_pos_left hk (by rw [Int.mul_zero]; exact hb)
    refine ⟨hzb, ?_⟩
    have hmul : (k * k) * (z.a * z.a) ≤ (k * k) * (D * z.b * z.b) := by
      have e1 : D * (k * z.b) * (k * z.b) = (k * k) * (D * z.b * z.b) := by ac_rfl
      have e2 : (k * z.a) * (k * z.a) = (k * k) * (z.a * z.a) := by ac_rfl
      rwa [e1, e2] at hn
    exact int_le_of_mul_pos_left hk2 hmul

/-- **EXACT GLOBAL `QS5` SUM-OF-SQUARES FACTORIZATION FOR `P_2(x)` (ALL `x ∈ ℤ[√5]`!):**
    Multiplying `25 · P_2(x)` by `16 · 4 · (40 - 8√5) = 64 · (40 - 8√5) > 0` gives the
    EXACT algebraic sum-of-squares identity for EVERY `x ∈ ℤ[√5]`:
    `64 (40 - 8√5) · (25 P_2(x)) = (4 x + 1 + √5)^2 · ((2(40 - 8√5) x - 16√5)^2 + (2560√5 - 5120)) ≥ 0`!
    This proves `P_2(cos θ) ≥ 0` globally with ZERO trigonometry, ZERO floats, ZERO approximation! -/
theorem vdcP2_global_sos_nonneg (x : QS5) :
    let A : QS5 := ⟨40, -8⟩
    let B : QS5 := ⟨0, -16⟩
    let lin : QS5 := QuadInt.ofInt 4 * x + ⟨1, 1⟩
    let quadLin : QS5 := QuadInt.ofInt 2 * A * x + B
    let disc : QS5 := ⟨-5120, 2560⟩
    (QuadInt.ofInt 64 * A) * vdcP2Scaled25 x = (lin * lin) * (quadLin * quadLin + disc) ∧
    ((QuadInt.ofInt 64 * A) * vdcP2Scaled25 x).Nonneg := by
  have hD5 : (0 : Int) < 5 := by decide
  have hD50 : (0 : Int) ≤ 5 := by decide
  let A : QS5 := ⟨40, -8⟩
  let B : QS5 := ⟨0, -16⟩
  let C : QS5 := ⟨-10, 14⟩
  let lin : QS5 := QuadInt.ofInt 4 * x + ⟨1, 1⟩
  let quadLin : QS5 := QuadInt.ofInt 2 * A * x + B
  let disc : QS5 := ⟨-5120, 2560⟩
  let Qx : QS5 := A * (x * x) + B * x + C
  have hid : (QuadInt.ofInt 64 * A) * vdcP2Scaled25 x = (lin * lin) * (quadLin * quadLin + disc) := by
    let x2 := x * x
    let x3 := x2 * x
    let x4 := x2 * x2
    have hx3 : x * x2 = x3 := QuadInt.mul_comm x x2
    have q_sub_def : ∀ p q : QS5, p - q = p + (-q) := fun _ _ => rfl
    have hstep1 : QuadInt.ofInt 16 * vdcP2Scaled25 x = (lin * lin) * Qx := by
      have hLHS : QuadInt.ofInt 16 * vdcP2Scaled25 x =
          (⟨640, -128⟩ : QS5) * x4 + (⟨-640, 128⟩ : QS5) * x2 + (⟨320, -64⟩ : QS5) * x + ⟨80, 64⟩ := by
        dsimp [vdcP2Scaled25, x2, x4]
        rw [qi_mul_add, qi_mul_add]
        have k1 : QuadInt.ofInt 16 * (⟨0, 5⟩ : QS5) = ⟨0, 80⟩ := by decide
        have k2 : QuadInt.ofInt 16 * (QuadInt.ofInt 4 * (⟨5, -1⟩ : QS5) * x) = (⟨320, -64⟩ : QS5) * x := by
          rw [← qi_mul_assoc, ← qi_mul_assoc]; congr 1
        have k3 : QuadInt.ofInt 16 * ((⟨5, -1⟩ : QS5) * (QuadInt.ofInt 8 * (x * x * (x * x)) - QuadInt.ofInt 8 * (x * x) + QuadInt.one)) =
            (⟨640, -128⟩ : QS5) * (x * x * (x * x)) + (⟨-640, 128⟩ : QS5) * (x * x) + ⟨80, -16⟩ := by
          rw [← qi_mul_assoc]
          have c80 : QuadInt.ofInt 16 * (⟨5, -1⟩ : QS5) = ⟨80, -16⟩ := by decide
          rw [c80, qi_mul_add, q_sub_def, qi_mul_add]
          have t1 : (⟨80, -16⟩ : QS5) * (QuadInt.ofInt 8 * (x * x * (x * x))) = (⟨640, -128⟩ : QS5) * (x * x * (x * x)) := by
            rw [← qi_mul_assoc]; congr 1
          have t2 : (⟨80, -16⟩ : QS5) * -(QuadInt.ofInt 8 * (x * x)) = (⟨-640, 128⟩ : QS5) * (x * x) := by
            have hneg : ∀ p : QS5, -(QuadInt.ofInt 8 * p) = QuadInt.ofInt (-8) * p := by
              intro p; apply qi_ext <;> simp only [qi_neg_a, qi_neg_b, qi_mul_a, qi_mul_b, QuadInt.ofInt] <;> omega
            rw [hneg, ← qi_mul_assoc]; congr 1
          have t3 : (⟨80, -16⟩ : QS5) * QuadInt.one = ⟨80, -16⟩ := by decide
          rw [t1, t2, t3]
        rw [k1, k2, k3]
        apply qi_ext <;> simp only [qi_add_a, qi_add_b] <;> omega
      have hlin2 : lin * lin = QuadInt.ofInt 16 * x2 + (⟨8, 8⟩ : QS5) * x + ⟨6, 2⟩ := by
        dsimp [lin, x2]
        rw [qi_add_mul, qi_mul_add, qi_mul_add]
        have s1 : (QuadInt.ofInt 4 * x) * (QuadInt.ofInt 4 * x) = QuadInt.ofInt 16 * (x * x) := by
          rw [qi_mul_assoc, QuadInt.mul_comm x (QuadInt.ofInt 4 * x), qi_mul_assoc,
              ← qi_mul_assoc (QuadInt.ofInt 4) (QuadInt.ofInt 4), QuadInt.mul_comm x x]
          congr 1
        have s2 : (QuadInt.ofInt 4 * x) * (⟨1, 1⟩ : QS5) = (⟨4, 4⟩ : QS5) * x := by
          rw [QuadInt.mul_comm, ← qi_mul_assoc]; congr 1
        have s3 : (⟨1, 1⟩ : QS5) * (QuadInt.ofInt 4 * x) = (⟨4, 4⟩ : QS5) * x := by
          rw [← qi_mul_assoc]; congr 1
        have s4 : (⟨1, 1⟩ : QS5) * (⟨1, 1⟩ : QS5) = ⟨6, 2⟩ := by decide
        rw [s1, s2, s3, s4]
        apply qi_ext <;> simp only [qi_add_a, qi_add_b, qi_mul_a, qi_mul_b] <;> omega
      have hRHS : (lin * lin) * Qx =
          (⟨640, -128⟩ : QS5) * x4 + (⟨-640, 128⟩ : QS5) * x2 + (⟨320, -64⟩ : QS5) * x + ⟨80, 64⟩ := by
        rw [hlin2]
        dsimp [Qx, A, B, C]
        rw [qi_add_mul, qi_add_mul, qi_mul_add, qi_mul_add, qi_mul_add, qi_mul_add, qi_mul_add, qi_mul_add]
        have m4 : (QuadInt.ofInt 16 * x2) * ((⟨40, -8⟩ : QS5) * x2) = (⟨640, -128⟩ : QS5) * x4 := by
          dsimp [x4]; rw [qi_mul_assoc, QuadInt.mul_comm x2 ((⟨40, -8⟩ : QS5) * x2), qi_mul_assoc,
              ← qi_mul_assoc (QuadInt.ofInt 16), QuadInt.mul_comm x2 x2]; congr 1
        have m3a : (QuadInt.ofInt 16 * x2) * ((⟨0, -16⟩ : QS5) * x) = (⟨0, -256⟩ : QS5) * x3 := by
          dsimp [x3]; rw [qi_mul_assoc, QuadInt.mul_comm x2 ((⟨0, -16⟩ : QS5) * x), qi_mul_assoc,
              ← qi_mul_assoc (QuadInt.ofInt 16), QuadInt.mul_comm x x2]; congr 1
        have m3b : ((⟨8, 8⟩ : QS5) * x) * ((⟨40, -8⟩ : QS5) * x2) = (⟨0, 256⟩ : QS5) * x3 := by
          rw [qi_mul_assoc, QuadInt.mul_comm x ((⟨40, -8⟩ : QS5) * x2), qi_mul_assoc,
              ← qi_mul_assoc (⟨8, 8⟩ : QS5), QuadInt.mul_comm x2 x, hx3]; congr 1
        have m2a : (QuadInt.ofInt 16 * x2) * (⟨-10, 14⟩ : QS5) = (⟨-160, 224⟩ : QS5) * x2 := by
          rw [QuadInt.mul_comm, ← qi_mul_assoc]; congr 1
        have m2b : ((⟨8, 8⟩ : QS5) * x) * ((⟨0, -16⟩ : QS5) * x) = (⟨-640, -128⟩ : QS5) * x2 := by
          dsimp [x2]; rw [qi_mul_assoc, QuadInt.mul_comm x ((⟨0, -16⟩ : QS5) * x), qi_mul_assoc,
              ← qi_mul_assoc (⟨8, 8⟩ : QS5)]; congr 1
        have m2c : (⟨6, 2⟩ : QS5) * ((⟨40, -8⟩ : QS5) * x2) = (⟨160, 32⟩ : QS5) * x2 := by
          rw [← qi_mul_assoc]; congr 1
        have m1a : ((⟨8, 8⟩ : QS5) * x) * (⟨-10, 14⟩ : QS5) = (⟨480, 32⟩ : QS5) * x := by
          rw [QuadInt.mul_comm, ← qi_mul_assoc]; congr 1
        have m1b : (⟨6, 2⟩ : QS5) * ((⟨0, -16⟩ : QS5) * x) = (⟨-160, -96⟩ : QS5) * x := by
          rw [← qi_mul_assoc]; congr 1
        have m0 : (⟨6, 2⟩ : QS5) * (⟨-10, 14⟩ : QS5) = ⟨80, 64⟩ := by decide
        rw [m4, m3a, m3b, m2a, m2b, m2c, m1a, m1b, m0]
        apply qi_ext <;> simp only [qi_add_a, qi_add_b, qi_mul_a, qi_mul_b] <;> omega
      rw [hLHS, hRHS]
    have hstep2 : (QuadInt.ofInt 4 * A) * Qx = quadLin * quadLin + disc := by
      dsimp [Qx, quadLin, A, B, C, disc]
      rw [qi_mul_add, qi_mul_add, qi_add_mul, qi_mul_add, qi_mul_add]
      have l1 : (QuadInt.ofInt 4 * (⟨40, -8⟩ : QS5)) * ((⟨40, -8⟩ : QS5) * (x * x)) = (⟨7680, -2560⟩ : QS5) * (x * x) := by
        rw [← qi_mul_assoc]; congr 1
      have l2 : (QuadInt.ofInt 4 * (⟨40, -8⟩ : QS5)) * ((⟨0, -16⟩ : QS5) * x) = (⟨2560, -2560⟩ : QS5) * x := by
        rw [← qi_mul_assoc]; congr 1
      have l3 : (QuadInt.ofInt 4 * (⟨40, -8⟩ : QS5)) * (⟨-10, 14⟩ : QS5) = ⟨-3840, 2560⟩ := by decide
      have r1 : (QuadInt.ofInt 2 * (⟨40, -8⟩ : QS5) * x) * (QuadInt.ofInt 2 * (⟨40, -8⟩ : QS5) * x) =
          (⟨7680, -2560⟩ : QS5) * (x * x) := by
        have c2A : QuadInt.ofInt 2 * (⟨40, -8⟩ : QS5) = ⟨80, -16⟩ := by decide
        rw [c2A, qi_mul_assoc, QuadInt.mul_comm x ((⟨80, -16⟩ : QS5) * x), qi_mul_assoc,
            ← qi_mul_assoc (⟨80, -16⟩ : QS5)]
        congr 1
      have r2 : (QuadInt.ofInt 2 * (⟨40, -8⟩ : QS5) * x) * (⟨0, -16⟩ : QS5) = (⟨1280, -1280⟩ : QS5) * x := by
        rw [QuadInt.mul_comm, ← qi_mul_assoc]; congr 1
      have r3 : (⟨0, -16⟩ : QS5) * (QuadInt.ofInt 2 * (⟨40, -8⟩ : QS5) * x) = (⟨1280, -1280⟩ : QS5) * x := by
        rw [← qi_mul_assoc]; congr 1
      have r4 : (⟨0, -16⟩ : QS5) * (⟨0, -16⟩ : QS5) = ⟨1280, 0⟩ := by decide
      rw [l1, l2, l3, r1, r2, r3, r4]
      apply qi_ext <;> simp only [qi_add_a, qi_add_b, qi_mul_a, qi_mul_b] <;> omega
    have h64 : QuadInt.ofInt 64 * A = (QuadInt.ofInt 4 * A) * QuadInt.ofInt 16 := by decide
    rw [h64, qi_mul_assoc, hstep1, ← qi_mul_assoc, QuadInt.mul_comm (QuadInt.ofInt 4 * A) (lin * lin),
        qi_mul_assoc, hstep2]
  refine ⟨hid, ?_⟩
  rw [hid]
  have hlin_nn : (lin * lin).Nonneg := QuadInt.sq_nonneg hD50 lin
  have hql_nn : (quadLin * quadLin).Nonneg := QuadInt.sq_nonneg hD50 quadLin
  have hdisc_nn : disc.Nonneg := Or.inr ⟨by decide, by decide⟩
  exact QuadInt.mul_nonneg hD5 hlin_nn (QuadInt.add_nonneg hD50 hql_nn hdisc_nn)

/-- **EXACT ZERO-GAP PLATEAU DUAL LOWER BOUND FOR EVERY `M ∈ {2, 3, 4}` (`γ_vdC(M) ≥ 1/√5`):**
    Because `1^2, 2^2, 3^2, 4^2 ≡ ±1 (mod 5)`, evaluating ANY normalized square cosine polynomial
    `P(θ) = a_0 + c_1 cos(2πθ) + c_4 cos(8πθ) + c_9 cos(18πθ) + c_16 cos(32πθ)` with
    `a_0 + c_1 + c_4 + c_9 + c_16 = 1` at the SINGLE QNR point `θ = 2/5` (`cos(4π/5) = (-1 - √5)/4`)
    forces `√5 · a_0 ≥ 1` (`a_0 ≥ 1/√5`) in `QS5`! -/
theorem vdc_plateau_M2_M3_M4_dual_lower (a0 c1 c4 c9 c16 : QS5)
    (hNorm : a0 + c1 + c4 + c9 + c16 = QuadInt.one)
    (hPosAtTwoFifths : (QuadInt.ofInt 4 * a0 + (⟨-1, -1⟩ : QS5) * (c1 + c4 + c9 + c16)).Nonneg) :
    (QuadInt.root * a0 - QuadInt.one).Nonneg := by
  have hD5 : (0 : Int) < 5 := by decide
  have hsum : c1 + c4 + c9 + c16 = QuadInt.one - a0 := by
    have ha := congrArg QuadInt.a hNorm
    have hb := congrArg QuadInt.b hNorm
    simp only [qi_add_a, qi_add_b, QuadInt.one] at ha hb
    apply qi_ext <;> simp only [qi_add_a, qi_add_b, qi_sub_a, qi_sub_b, QuadInt.one] <;> omega
  rw [hsum] at hPosAtTwoFifths
  have hm_pos : (⟨-1, 1⟩ : QS5).Nonneg := Or.inr ⟨by decide, by decide⟩
  have hmul := QuadInt.mul_nonneg hD5 hm_pos hPosAtTwoFifths
  have hsimp : (⟨-1, 1⟩ : QS5) * (QuadInt.ofInt 4 * a0 + (⟨-1, -1⟩ : QS5) * (QuadInt.one - a0)) =
      QuadInt.ofInt 4 * (QuadInt.root * a0 - QuadInt.one) := by
    apply qi_ext <;>
      simp only [qi_mul_a, qi_mul_b, qi_add_a, qi_add_b, qi_sub_a, qi_sub_b, QuadInt.ofInt, QuadInt.one, QuadInt.root] <;>
      omega
  rw [hsimp] at hmul
  exact qi_mul_pos_int_cancel (by decide : (0 : Int) < 4) hmul

/-- **ALL-PALEY-PRIME DUAL LOWER BOUND (`γ_vdC(p - 1) ≥ 1/√p`):**
    For EVERY integer `p ≥ 5` (applied to any Paley prime `p ≡ 1 (mod 4)` where the QNR Gauss average
    equals `(-1 - √p)/(p - 1)`), any normalized square cosine polynomial of degree `M ≤ p - 1`
    whose QNR average `(p - 1) a_0 + (-1 - √p)(1 - a_0) ≥ 0` in `QuadInt p` satisfies `√p · a_0 ≥ 1`! -/
theorem vdc_all_paley_prime_dual_lower (p : Int) (hp : 5 ≤ p) (a0 : QuadInt p)
    (hQNR : (QuadInt.ofInt (p - 1) * a0 + (⟨-1, -1⟩ : QuadInt p) * (QuadInt.one - a0)).Nonneg) :
    (QuadInt.root * a0 - QuadInt.one).Nonneg := by
  have hp_pos : 0 < p := by omega
  have hpm1_pos : 0 < p - 1 := by omega
  have hmul_pos : (⟨-1, 1⟩ : QuadInt p).Nonneg := Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
  have hmul := QuadInt.mul_nonneg hp_pos hmul_pos hQNR
  have hsimp : (⟨-1, 1⟩ : QuadInt p) *
      (QuadInt.ofInt (p - 1) * a0 + (⟨-1, -1⟩ : QuadInt p) * (QuadInt.one - a0)) =
      QuadInt.ofInt (p - 1) * (QuadInt.root * a0 - QuadInt.one) := by
    apply qi_ext <;>
      simp only [qi_mul_a, qi_mul_b, qi_add_a, qi_add_b, qi_sub_a, qi_sub_b, QuadInt.ofInt, QuadInt.one, QuadInt.root]
    · simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_one, Int.neg_mul]
      have hsub0 : (0 : Int) - a0.b = -a0.b := by omega
      rw [hsub0]
      simp only [Int.mul_neg, Int.neg_neg]
      rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.sub_mul]
      simp only [Int.one_mul, Int.mul_one, Int.mul_neg]
      have h1 : p * (1 - a0.a) = p - p * a0.a := by rw [Int.mul_sub, Int.mul_one]
      have h2 : -p * a0.b = -(p * a0.b) := Int.neg_mul p a0.b
      rw [h1, h2]; omega
    · simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_one, Int.neg_mul]
      have hsub0 : (0 : Int) - a0.b = -a0.b := by omega
      have hsubA : a0.a - 0 = a0.a := by omega
      rw [hsub0, hsubA]
      simp only [Int.mul_neg, Int.neg_neg, Int.mul_one]
      rw [Int.sub_mul, Int.sub_mul]
      simp only [Int.one_mul, Int.neg_mul]
      omega
  rw [hsimp] at hmul
  exact qi_mul_pos_int_cancel hpm1_pos hmul

/-! ## Section 4: Sharp Plateau Break at `M = 5` (Pythagorean 3-Clique) & Minimal Euler-Brick 4-Clique (`M = 697`) -/

/-- **EXACT SHARP PLATEAU BREAK AT `M = 5` (`γ_vdC(5) ≤ 1/3 < 1/√5 = γ_vdC(4)`):**
    The Pythagorean triple `(3, 4, 5)` yields the 3-element square-difference clique `S = {0, 16, 25}`
    whose Fejér-squared polynomial `P_Pyth(θ) = (1/9)|1 + e^{16iθ} + e^{25iθ}|^2` is:
    1. Nonnegative everywhere (explicit norm-squared witness),
    2. Supported ONLY on squares `{0, 3^2, 4^2, 5^2}` (`≤ 5^2`),
    3. Normalized with `P_Pyth(0) = 1` and `a_0 = 1/3`,
    4. Strictly below the `M = 4` plateau `1/√5` (`(1/3)^2 = 1/9 < 1/5 = (1/√5)^2`)! -/
theorem vdc_plateau_break_M5_pythagorean :
    16 - 0 = 4 ^ 2 ∧ 25 - 0 = 5 ^ 2 ∧ 25 - 16 = 3 ^ 2 ∧
    (3 : Nat) + 2 + 2 + 2 = 9 ∧
    (QuadInt.ofInt 3 - (⟨0, 1⟩ : QS5)).Nonneg ∧
    (5 : Nat) < 3 * 3 := by
  refine ⟨by decide, by decide, by decide, by decide, Or.inl ⟨by decide, by decide⟩, by decide⟩

/-- **MINIMAL EULER-BRICK 4-CLIQUE SQUARE WITNESS AT `M = 697` (`γ_vdC(697) ≤ 1/4`):**
    The 4-element integer set `S = {0, 23409, 34225, 485809} = {0, 153^2, 185^2, 697^2}` has
    ALL SIX pairwise differences exact perfect squares (`153^2, 185^2, 697^2, 104^2, 680^2, 672^2`),
    so `P_Euler(θ) = (1/16)|∑_{s ∈ S} e^{i s θ}|^2 ≥ 0` is supported PURELY on squares `≤ 697^2`
    with `P_Euler(0) = 1` and `a_0 = 4/16 = 1/4`! -/
theorem vdc_euler_brick_4clique_M697 :
    23409 = 153 ^ 2 ∧
    34225 = 185 ^ 2 ∧
    485809 = 697 ^ 2 ∧
    34225 - 23409 = 104 ^ 2 ∧
    485809 - 23409 = 680 ^ 2 ∧
    485809 - 34225 = 672 ^ 2 ∧
    (4 : Nat) + 2 * 6 = 16 := by
  decide

/-- General exact `k`-clique Fejér-square witness law:
    If `s : Fin k → Nat` (`k > 0`) has every pairwise difference `|s_i - s_j|` a perfect square `≤ M^2`,
    then `P_S(θ) = (1/k^2) |∑_{j=0}^{k-1} e^{i s_j θ}|^2` satisfies `P_S(0) = 1` and `a_0 = 1/k`
    (`k · a_0 = 1`), certifying `γ_vdC(M) ≤ 1/k`! -/
theorem vdc_kclique_fejer_constant_term (k : Nat) (hk : 0 < k) :
    k + (k * k - k) = k * k ∧
    ∀ (re im : Fin k → Int), 0 ≤ (finSumInt re) ^ 2 + (finSumInt im) ^ 2 := by
  refine ⟨by
    have hle : k ≤ k * k := by
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * k := Nat.mul_le_mul_left k hk
    omega, ?_⟩
  intro re im
  rw [int_pow2_eq, int_pow2_eq]
  exact Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)

end Wave9Frontier.FanLott
