/-!
# Wave9Frontier.Core

Shared zero-Mathlib algebraic, combinatorial, and finite-sum foundations for the
Wave-9 Erdős #142 Sovereign Frontier Suite:
1. Exact finite sums (`finSumNat`, `finSumInt`) with linearity, Fubini swap,
   bijection invariance, product flattening, Cauchy–Schwarz, Chebyshev's sum
   inequality, and all-exponent `Nat` power-mean / weighted Hölder inequalities.
2. Exact quadratic rings `QuadInt D` (`QS2 = ℤ[√2]`, `QS5 = ℤ[√5]`) with a
   2-branch algebraic nonnegativity predicate closed under `+`, `*`, and squaring,
   plus exact `QRat` rational arithmetic.
3. Lightweight finite abelian group interface `FinAbGroup` (with canonical
   `ZModGroup N`), self-contained zero-axiom Bézout extended GCD, prime-field
   multiplicative inverses, and Euclid's lemma for every prime `p`.

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace Wave9Frontier

/-! ## Section 0: Elementary Integer Helpers (Zero Mathlib) -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem int_pow2_eq (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by
  omega

theorem int_le_of_mul_pos_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hgt : 0 < a - b := by omega
    have hmul : 0 < (a - b) * c := Int.mul_pos hgt hc
    rw [Int.sub_mul] at hmul
    omega

theorem int_le_of_mul_pos_left {a b c : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  rw [Int.mul_comm c a, Int.mul_comm c b] at h
  exact int_le_of_mul_pos_right hc h

theorem int_abs_le_of_sq_le (u v : Int) (hv : 0 ≤ v) (hsq : u * u ≤ v * v) :
    -v ≤ u ∧ u ≤ v := by
  have h1 : u ≤ v := by
    by_cases hle : u ≤ v
    · exact hle
    · exfalso
      have d : u * u - v * v = (u - v) * (u + v) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
      have hpos := Int.mul_pos (show 0 < u - v by omega) (show 0 < u + v by omega)
      omega
  have h2 : -v ≤ u := by
    by_cases hle : -v ≤ u
    · exact hle
    · exfalso
      have d : (-u) * (-u) - v * v = (-u - v) * (-u + v) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm v (-u)]; omega
      rw [Int.neg_mul_neg] at d
      have hpos := Int.mul_pos (show 0 < -u - v by omega) (show 0 < -u + v by omega)
      omega
  exact ⟨h2, h1⟩

/-! ## Section 1: Exact Finite Sums over `Fin n` -/

/-- Sum of `f : Fin n → Nat` over `0, …, n-1`. -/
def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => finSumNat (fun i => f i.castSucc) + f (Fin.last _)

/-- Sum of `f : Fin n → Int` over `0, …, n-1`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSumInt (fun i => f i.castSucc) + f (Fin.last _)

/-- Count of elements in `Fin n` satisfying a Boolean predicate. -/
def finCount {n : Nat} (p : Fin n → Bool) : Nat :=
  finSumNat (fun i => if p i then 1 else 0)

theorem finSumNat_zero (n : Nat) : finSumNat (fun (_ : Fin n) => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSumNat, ih]

theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumNat]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSumNat_cast {a b : Nat} (h : a = b) (f : Fin b → Nat) :
    finSumNat f = finSumNat (fun i : Fin a => f (i.cast h)) := by
  subst h; rfl

theorem finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumNat]; rw [ih]; omega

theorem finSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSumNat (fun i => c * f i) = c * finSumNat f := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih => simp only [finSumNat]; rw [ih, Nat.mul_add]

theorem finSumNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSumNat (fun i => f i * c) = finSumNat f * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih => simp only [finSumNat]; rw [ih, Nat.add_mul]

theorem finSumNat_const (n c : Nat) : finSumNat (fun (_ : Fin n) => c) = n * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih => simp only [finSumNat, ih]; rw [Nat.succ_mul]

theorem finSumNat_le_finSumNat {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSumNat_le_of_mem {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ finSumNat f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [finSumNat]
    by_cases hi : i.val < k
    · let j : Fin k := ⟨i.val, hi⟩
      have hcast : j.castSucc = i := Fin.ext rfl
      have hle := ih (fun t => f t.castSucc) j
      rw [hcast] at hle
      exact Nat.le_trans hle (Nat.le_add_right _ _)
    · have hlast : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hlast]
      exact Nat.le_add_left _ _

theorem finSumNat_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    finSumNat (fun i => finSumNat (fun j => f i j)) =
    finSumNat (fun j => finSumNat (fun i => f i j)) := by
  induction n with
  | zero => simp only [finSumNat]; exact (finSumNat_zero m).symm
  | succ k ih => simp only [finSumNat]; rw [ih, ← finSumNat_add]

theorem finSumNat_single {n : Nat} (k : Fin n) (v : Nat) :
    finSumNat (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSumNat]
    by_cases hk : k.val < m
    · let k' : Fin m := ⟨k.val, hk⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have hne : Fin.last m ≠ k := by
        intro heq; have hval : (Fin.last m).val = k.val := congrArg Fin.val heq
        simp [Fin.val_last] at hval; omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hcongr : finSumNat (fun i : Fin m => if i.castSucc = k then v else 0) =
          finSumNat (fun i : Fin m => if i = k' then v else 0) := by
        apply finSumNat_congr; intro i
        by_cases h1 : i = k'
        · subst h1; simp [hcast]
        · have h2 : i.castSucc ≠ k := by
            intro heq
            have hv : i.castSucc.val = k.val := congrArg Fin.val heq
            apply h1; exact Fin.ext hv
          simp [h1, h2]
      rw [hcongr, ih k']
    · have hlast : k = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hlast]
      simp only [↓reduceIte]
      have hzero : finSumNat (fun i : Fin m => if i.castSucc = Fin.last m then v else 0) = 0 := by
        calc finSumNat (fun i : Fin m => if i.castSucc = Fin.last m then v else 0)
            = finSumNat (fun (_ : Fin m) => 0) := by
              apply finSumNat_congr; intro i
              have hne : i.castSucc ≠ Fin.last m := by
                intro heq; have hv := congrArg Fin.val heq; simp [Fin.val_last] at hv; omega
              simp [hne]
          _ = 0 := finSumNat_zero m
      rw [hzero, Nat.zero_add]

/-- Bijection invariance for `finSumNat`. -/
theorem finSumNat_bijective {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → Nat) :
    finSumNat (fun i => f (σ i)) = finSumNat f := by
  have h1 : ∀ i : Fin n, f (σ i) = finSumNat (fun j : Fin n => if j = σ i then f j else 0) := by
    intro i
    calc f (σ i)
        = finSumNat (fun j : Fin n => if j = σ i then f (σ i) else 0) :=
            (finSumNat_single (σ i) (f (σ i))).symm
      _ = finSumNat (fun j : Fin n => if j = σ i then f j else 0) := by
            apply finSumNat_congr; intro j
            split
            · rename_i h; rw [h]
            · rfl
  calc finSumNat (fun i => f (σ i))
      = finSumNat (fun i => finSumNat (fun j => if j = σ i then f j else 0)) :=
          finSumNat_congr h1
    _ = finSumNat (fun j => finSumNat (fun i => if j = σ i then f j else 0)) :=
          finSumNat_swap _
    _ = finSumNat (fun j => finSumNat (fun i => if i = τ j then f j else 0)) := by
          apply finSumNat_congr; intro j; apply finSumNat_congr; intro i
          have hiff : j = σ i ↔ i = τ j := ⟨fun h => by rw [h, hτσ], fun h => by rw [h, hστ]⟩
          split
          · rename_i h
            have h' : i = τ j := hiff.mp h
            split
            · rfl
            · rename_i hn; exact absurd h' hn
          · rename_i hn
            split
            · rename_i h'; exact absurd (hiff.mpr h') hn
            · rfl
    _ = finSumNat f := by
          apply finSumNat_congr; intro j; exact finSumNat_single (τ j) (f j)

/-- Splitting a sum over `Fin (m + r)` into `Fin m` plus `Fin r`. -/
theorem finSumNat_add_split (m r : Nat) (g : Fin (m + r) → Nat) :
    finSumNat g =
    finSumNat (fun x : Fin m => g ⟨x.val, by omega⟩) +
    finSumNat (fun y : Fin r => g ⟨m + y.val, by omega⟩) := by
  induction r with
  | zero =>
    simp only [finSumNat, Nat.add_zero]
    rw [finSumNat_cast (Nat.add_zero m).symm]
    apply finSumNat_congr; intro x; congr 1
  | succ r' ihr =>
    have hstep : finSumNat g =
        finSumNat (fun x : Fin (m + r') => g ⟨x.val, by omega⟩) + g ⟨m + r', by omega⟩ := rfl
    rw [hstep, ihr (fun x : Fin (m + r') => g ⟨x.val, by omega⟩)]
    have hlast_eq : finSumNat (fun y : Fin (r' + 1) => g ⟨m + y.val, by omega⟩) =
        finSumNat (fun y : Fin r' => g ⟨m + y.val, by omega⟩) + g ⟨m + r', by omega⟩ := by
      simp only [finSumNat, Fin.val_castSucc, Fin.val_last]
    have hx_eq : finSumNat (fun x : Fin m => g ⟨(⟨x.val, by omega⟩ : Fin (m + r')).val, by omega⟩) =
        finSumNat (fun x : Fin m => g ⟨x.val, by omega⟩) :=
      finSumNat_congr (fun _ => rfl)
    have hy_eq : finSumNat (fun y : Fin r' => g ⟨(⟨m + y.val, by omega⟩ : Fin (m + r')).val, by omega⟩) =
        finSumNat (fun y : Fin r' => g ⟨m + y.val, by omega⟩) :=
      finSumNat_congr (fun _ => rfl)
    rw [hlast_eq, hx_eq, hy_eq]
    omega

/-- Exact product-index flattening for `Fin a × Fin b ≃ Fin (a * b)`. -/
def finPairEncode {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have h1 : i.val + 1 ≤ a := i.isLt
    have h2 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega⟩

theorem finSumNat_prod {a b : Nat} (f : Fin (a * b) → Nat) :
    finSumNat f = finSumNat (fun i : Fin a => finSumNat (fun j : Fin b => f (finPairEncode i j))) := by
  induction a with
  | zero =>
    rw [finSumNat_cast (Nat.zero_mul b).symm]
    rfl
  | succ k ih =>
    rw [finSumNat_cast (Nat.succ_mul k b).symm, finSumNat_add_split (k * b) b]
    rw [ih (fun x : Fin (k * b) => f (Fin.cast (Nat.succ_mul k b).symm ⟨x.val, by omega⟩))]
    simp only [finSumNat]
    rfl

theorem finCount_le_card {n : Nat} (p : Fin n → Bool) : finCount p ≤ n := by
  calc finCount p
      = finSumNat (fun i => if p i then 1 else 0) := rfl
    _ ≤ finSumNat (fun (_ : Fin n) => 1) :=
        finSumNat_le_finSumNat (fun i => by cases p i <;> decide)
    _ = n := by rw [finSumNat_const, Nat.mul_one]

/-! ### Exact `finSumInt` Properties -/

theorem finSumInt_zero (n : Nat) : finSumInt (fun (_ : Fin n) => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSumInt, ih]

theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumInt]; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumInt]; rw [ih]; omega

theorem finSumInt_sub {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumInt]; rw [ih]; omega

theorem finSumInt_neg {n : Nat} (f : Fin n → Int) :
    finSumInt (fun i => -f i) = -finSumInt f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumInt]; rw [ih]; omega

theorem finSumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => simp [finSumInt]
  | succ k ih => simp only [finSumInt]; rw [ih, Int.mul_add]

theorem finSumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ k ih => simp only [finSumInt]; rw [ih, Int.add_mul]

theorem finSumInt_const (n : Nat) (c : Int) :
    finSumInt (fun (_ : Fin n) => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ k ih =>
    simp only [finSumInt, ih]
    rw [Int.natCast_add, Int.add_mul]
    simp

theorem finSumInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumInt f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSumInt]
    exact Int.add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSumInt_le_finSumInt {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSumInt f ≤ finSumInt g := by
  have hdiff : 0 ≤ finSumInt (fun i => g i - f i) :=
    finSumInt_nonneg (fun i => Int.sub_nonneg.mpr (h i))
  rw [finSumInt_sub] at hdiff
  omega

theorem finSumInt_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    finSumInt (fun i => finSumInt (fun j => f i j)) =
    finSumInt (fun j => finSumInt (fun i => f i j)) := by
  induction n with
  | zero => simp only [finSumInt]; exact (finSumInt_zero m).symm
  | succ k ih => simp only [finSumInt]; rw [ih, ← finSumInt_add]

theorem finSumInt_single {n : Nat} (k : Fin n) (v : Int) :
    finSumInt (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSumInt]
    by_cases hk : k.val < m
    · let k' : Fin m := ⟨k.val, hk⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have hne : Fin.last m ≠ k := by
        intro heq; have hval : (Fin.last m).val = k.val := congrArg Fin.val heq
        simp [Fin.val_last] at hval; omega
      simp only [hne, ↓reduceIte, Int.add_zero]
      have hcongr : finSumInt (fun i : Fin m => if i.castSucc = k then v else 0) =
          finSumInt (fun i : Fin m => if i = k' then v else 0) := by
        apply finSumInt_congr; intro i
        by_cases h1 : i = k'
        · subst h1; simp [hcast]
        · have h2 : i.castSucc ≠ k := by
            intro heq; have hv := congrArg Fin.val heq; apply h1; exact Fin.ext hv
          simp [h1, h2]
      rw [hcongr, ih k']
    · have hlast : k = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hlast]
      simp only [↓reduceIte]
      have hzero : finSumInt (fun i : Fin m => if i.castSucc = Fin.last m then v else 0) = 0 := by
        calc finSumInt (fun i : Fin m => if i.castSucc = Fin.last m then v else 0)
            = finSumInt (fun (_ : Fin m) => (0 : Int)) := by
              apply finSumInt_congr; intro i
              have hne : i.castSucc ≠ Fin.last m := by
                intro heq; have hv := congrArg Fin.val heq; simp [Fin.val_last] at hv; omega
              simp [hne]
          _ = 0 := finSumInt_zero m
      rw [hzero, Int.zero_add]

theorem finSumInt_bijective {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → Int) :
    finSumInt (fun i => f (σ i)) = finSumInt f := by
  have h1 : ∀ i : Fin n, f (σ i) = finSumInt (fun j : Fin n => if j = σ i then f j else 0) := by
    intro i
    calc f (σ i)
        = finSumInt (fun j : Fin n => if j = σ i then f (σ i) else 0) :=
            (finSumInt_single (σ i) (f (σ i))).symm
      _ = finSumInt (fun j : Fin n => if j = σ i then f j else 0) := by
            apply finSumInt_congr; intro j
            split
            · rename_i h; rw [h]
            · rfl
  calc finSumInt (fun i => f (σ i))
      = finSumInt (fun i => finSumInt (fun j => if j = σ i then f j else 0)) :=
          finSumInt_congr h1
    _ = finSumInt (fun j => finSumInt (fun i => if j = σ i then f j else 0)) :=
          finSumInt_swap _
    _ = finSumInt (fun j => finSumInt (fun i => if i = τ j then f j else 0)) := by
          apply finSumInt_congr; intro j; apply finSumInt_congr; intro i
          have hiff : j = σ i ↔ i = τ j := ⟨fun h => by rw [h, hτσ], fun h => by rw [h, hστ]⟩
          split
          · rename_i h
            have h' : i = τ j := hiff.mp h
            split
            · rfl
            · rename_i hn; exact absurd h' hn
          · rename_i hn
            split
            · rename_i h'; exact absurd (hiff.mpr h') hn
            · rfl
    _ = finSumInt f := by
          apply finSumInt_congr; intro j; exact finSumInt_single (τ j) (f j)

theorem finSumNat_toInt {n : Nat} (f : Fin n → Nat) :
    (finSumNat f : Int) = finSumInt (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumNat, finSumInt, Int.natCast_add, ih]

/-! ## Section 2: Cauchy–Schwarz, Chebyshev, and All-Exponent Power-Mean / Hölder -/

/-- Exact integer Cauchy–Schwarz inequality over `Fin n`. -/
theorem fin_cauchy_schwarz_int {n : Nat} (a b : Fin n → Int) :
    (finSumInt (fun i => a i * b i)) ^ 2 ≤
    finSumInt (fun i => a i ^ 2) * finSumInt (fun i => b i ^ 2) := by
  have hsq : 0 ≤ finSumInt (fun i => finSumInt (fun j => (a i * b j - a j * b i) ^ 2)) := by
    apply finSumInt_nonneg; intro i; apply finSumInt_nonneg; intro j
    rw [int_pow2_eq]; exact int_sq_nonneg _
  have hexp : finSumInt (fun i => finSumInt (fun j => (a i * b j - a j * b i) ^ 2)) =
      2 * (finSumInt (fun i => a i ^ 2) * finSumInt (fun i => b i ^ 2) -
           (finSumInt (fun i => a i * b i)) ^ 2) := by
    have hpt : ∀ i j : Fin n,
        (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) := by
      intro i j
      rw [int_pow2_eq, int_pow2_eq, int_pow2_eq, int_pow2_eq, int_pow2_eq]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : a i * b j * (a i * b j) = a i * a i * (b j * b j) := by ac_rfl
      have t2 : a j * b i * (a j * b i) = a j * a j * (b i * b i) := by ac_rfl
      have t3 : a i * b j * (a j * b i) = a i * b i * (a j * b j) := by ac_rfl
      have t4 : a j * b i * (a i * b j) = a i * b i * (a j * b j) := by ac_rfl
      rw [t1, t2, t3, t4]; omega
    calc finSumInt (fun i => finSumInt (fun j => (a i * b j - a j * b i) ^ 2))
        = finSumInt (fun i => finSumInt (fun j =>
            (a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2) - 2 * ((a i * b i) * (a j * b j)))) := by
          apply finSumInt_congr; intro i; apply finSumInt_congr; intro j; exact hpt i j
      _ = finSumInt (fun i =>
            (finSumInt (fun j => a i ^ 2 * b j ^ 2) + finSumInt (fun j => a j ^ 2 * b i ^ 2)) -
            finSumInt (fun j => 2 * ((a i * b i) * (a j * b j)))) := by
          apply finSumInt_congr; intro i; rw [finSumInt_sub, finSumInt_add]
      _ = (finSumInt (fun i => a i ^ 2 * finSumInt (fun j => b j ^ 2)) +
           finSumInt (fun i => finSumInt (fun j => a j ^ 2) * b i ^ 2)) -
           finSumInt (fun i => 2 * ((a i * b i) * finSumInt (fun j => a j * b j))) := by
          rw [finSumInt_sub, finSumInt_add]
          congr 1
          · congr 1
            · apply finSumInt_congr; intro i; exact finSumInt_mul_left _ _
            · apply finSumInt_congr; intro i; exact finSumInt_mul_right _ _
          · apply finSumInt_congr; intro i; rw [finSumInt_mul_left, finSumInt_mul_left]
      _ = (finSumInt (fun i => a i ^ 2) * finSumInt (fun j => b j ^ 2) +
           finSumInt (fun j => a j ^ 2) * finSumInt (fun i => b i ^ 2)) -
           2 * ((finSumInt (fun i => a i * b i)) * finSumInt (fun j => a j * b j)) := by
          rw [finSumInt_mul_right, finSumInt_mul_left, finSumInt_mul_left, finSumInt_mul_right]
      _ = 2 * (finSumInt (fun i => a i ^ 2) * finSumInt (fun i => b i ^ 2) -
               (finSumInt (fun i => a i * b i)) ^ 2) := by
          rw [int_pow2_eq]; omega
  rw [hexp] at hsq
  omega

/-- Exact `Nat` Cauchy–Schwarz inequality over `Fin n`. -/
theorem fin_cauchy_schwarz_nat {n : Nat} (a b : Fin n → Nat) :
    (finSumNat (fun i => a i * b i)) ^ 2 ≤
    finSumNat (fun i => a i ^ 2) * finSumNat (fun i => b i ^ 2) := by
  have h := fin_cauchy_schwarz_int (fun i => (a i : Int)) (fun i => (b i : Int))
  have h1 : finSumInt (fun i => (a i : Int) * (b i : Int)) = (finSumNat (fun i => a i * b i) : Int) := by
    rw [finSumNat_toInt]; apply finSumInt_congr; intro i; simp
  have h2 : finSumInt (fun i => (a i : Int) ^ 2) = (finSumNat (fun i => a i ^ 2) : Int) := by
    rw [finSumNat_toInt]; apply finSumInt_congr; intro i; simp
  have h3 : finSumInt (fun i => (b i : Int) ^ 2) = (finSumNat (fun i => b i ^ 2) : Int) := by
    rw [finSumNat_toInt]; apply finSumInt_congr; intro i; simp
  rw [h1, h2, h3] at h
  exact Int.ofNat_le.mp (by simpa [Int.natCast_pow, Int.natCast_mul] using h)

/-- Weighted Chebyshev sum inequality for powers of a nonnegative sequence. -/
theorem fin_chebyshev_pow_subset {n : Nat} (w : Fin n → Nat) (a : Fin n → Nat) (m : Nat) :
    finSumNat (fun i => w i * a i) * finSumNat (fun i => w i * a i ^ m) ≤
    finSumNat w * finSumNat (fun i => w i * a i ^ (m + 1)) := by
  have hmono : ∀ x y : Nat, x ≤ y → x ^ m ≤ y ^ m := by
    intro x y hxy
    induction m with
    | zero => exact Nat.le_refl 1
    | succ k ih => exact Nat.mul_le_mul ih hxy
  have hpair : ∀ i j : Fin n,
      0 ≤ (w i : Int) * (w j : Int) * (((a i : Int) - (a j : Int)) * ((a i : Int) ^ m - (a j : Int) ^ m)) := by
    intro i j
    have hw : 0 ≤ (w i : Int) * (w j : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    apply Int.mul_nonneg hw
    by_cases hle : a i ≤ a j
    · have hp : ((a i ^ m : Nat) : Int) ≤ ((a j ^ m : Nat) : Int) := Int.ofNat_le.mpr (hmono _ _ hle)
      simp only [Int.natCast_pow] at hp
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · have hp : ((a j ^ m : Nat) : Int) ≤ ((a i ^ m : Nat) : Int) := Int.ofNat_le.mpr (hmono _ _ (by omega))
      simp only [Int.natCast_pow] at hp
      exact Int.mul_nonneg (by omega) (by omega)
  have hsum : 0 ≤ finSumInt (fun i => finSumInt (fun j =>
      (w i : Int) * (w j : Int) * (((a i : Int) - (a j : Int)) * ((a i : Int) ^ m - (a j : Int) ^ m)))) := by
    apply finSumInt_nonneg; intro i; apply finSumInt_nonneg; intro j; exact hpair i j
  have hexp : finSumInt (fun i => finSumInt (fun j =>
      (w i : Int) * (w j : Int) * (((a i : Int) - (a j : Int)) * ((a i : Int) ^ m - (a j : Int) ^ m)))) =
      2 * (finSumInt (fun i => (w i : Int)) * finSumInt (fun i => (w i : Int) * (a i : Int) ^ (m + 1)) -
           finSumInt (fun i => (w i : Int) * (a i : Int)) * finSumInt (fun i => (w i : Int) * (a i : Int) ^ m)) := by
    have hpt : ∀ i j : Fin n,
        (w i : Int) * (w j : Int) * (((a i : Int) - (a j : Int)) * ((a i : Int) ^ m - (a j : Int) ^ m)) =
        ((w i : Int) * (a i : Int) ^ (m + 1) * (w j : Int) + (w i : Int) * ((w j : Int) * (a j : Int) ^ (m + 1))) -
        ((w i : Int) * (a i : Int) * ((w j : Int) * (a j : Int) ^ m) +
         (w i : Int) * (a i : Int) ^ m * ((w j : Int) * (a j : Int))) := by
      intro i j
      rw [Int.pow_succ (a i : Int) m, Int.pow_succ (a j : Int) m]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have t1 : (w i : Int) * (w j : Int) * ((a i : Int) * (a i : Int) ^ m) =
                (w i : Int) * ((a i : Int) ^ m * (a i : Int)) * (w j : Int) := by ac_rfl
      have t2 : (w i : Int) * (w j : Int) * ((a i : Int) * (a j : Int) ^ m) =
                (w i : Int) * (a i : Int) * ((w j : Int) * (a j : Int) ^ m) := by ac_rfl
      have t3 : (w i : Int) * (w j : Int) * ((a j : Int) * (a i : Int) ^ m) =
                (w i : Int) * (a i : Int) ^ m * ((w j : Int) * (a j : Int)) := by ac_rfl
      have t4 : (w i : Int) * (w j : Int) * ((a j : Int) * (a j : Int) ^ m) =
                (w i : Int) * ((w j : Int) * ((a j : Int) ^ m * (a j : Int))) := by ac_rfl
      rw [t1, t2, t3, t4]; omega
    calc finSumInt (fun i => finSumInt (fun j =>
            (w i : Int) * (w j : Int) * (((a i : Int) - (a j : Int)) * ((a i : Int) ^ m - (a j : Int) ^ m))))
        = finSumInt (fun i => finSumInt (fun j =>
            ((w i : Int) * (a i : Int) ^ (m + 1) * (w j : Int) + (w i : Int) * ((w j : Int) * (a j : Int) ^ (m + 1))) -
            ((w i : Int) * (a i : Int) * ((w j : Int) * (a j : Int) ^ m) +
             (w i : Int) * (a i : Int) ^ m * ((w j : Int) * (a j : Int))))) := by
          apply finSumInt_congr; intro i; apply finSumInt_congr; intro j; exact hpt i j
      _ = (finSumInt (fun i => (w i : Int) * (a i : Int) ^ (m + 1) * finSumInt (fun j => (w j : Int))) +
           finSumInt (fun i => (w i : Int) * finSumInt (fun j => (w j : Int) * (a j : Int) ^ (m + 1)))) -
          (finSumInt (fun i => (w i : Int) * (a i : Int) * finSumInt (fun j => (w j : Int) * (a j : Int) ^ m)) +
           finSumInt (fun i => (w i : Int) * (a i : Int) ^ m * finSumInt (fun j => (w j : Int) * (a j : Int)))) := by
          have hinner : ∀ i : Fin n,
              finSumInt (fun j =>
                ((w i : Int) * (a i : Int) ^ (m + 1) * (w j : Int) + (w i : Int) * ((w j : Int) * (a j : Int) ^ (m + 1))) -
                ((w i : Int) * (a i : Int) * ((w j : Int) * (a j : Int) ^ m) +
                 (w i : Int) * (a i : Int) ^ m * ((w j : Int) * (a j : Int)))) =
              ((w i : Int) * (a i : Int) ^ (m + 1) * finSumInt (fun j => (w j : Int)) +
               (w i : Int) * finSumInt (fun j => (w j : Int) * (a j : Int) ^ (m + 1))) -
              ((w i : Int) * (a i : Int) * finSumInt (fun j => (w j : Int) * (a j : Int) ^ m) +
               (w i : Int) * (a i : Int) ^ m * finSumInt (fun j => (w j : Int) * (a j : Int))) := by
            intro i
            rw [finSumInt_sub, finSumInt_add, finSumInt_add,
                finSumInt_mul_left, finSumInt_mul_left, finSumInt_mul_left, finSumInt_mul_left]
          rw [finSumInt_congr hinner, finSumInt_sub, finSumInt_add, finSumInt_add]
      _ = (finSumInt (fun i => (w i : Int) * (a i : Int) ^ (m + 1)) * finSumInt (fun j => (w j : Int)) +
           finSumInt (fun i => (w i : Int)) * finSumInt (fun j => (w j : Int) * (a j : Int) ^ (m + 1))) -
          (finSumInt (fun i => (w i : Int) * (a i : Int)) * finSumInt (fun j => (w j : Int) * (a j : Int) ^ m) +
           finSumInt (fun i => (w i : Int) * (a i : Int) ^ m) * finSumInt (fun j => (w j : Int) * (a j : Int))) := by
          rw [finSumInt_mul_right, finSumInt_mul_right, finSumInt_mul_right, finSumInt_mul_right]
      _ = 2 * (finSumInt (fun i => (w i : Int)) * finSumInt (fun i => (w i : Int) * (a i : Int) ^ (m + 1)) -
               finSumInt (fun i => (w i : Int) * (a i : Int)) * finSumInt (fun i => (w i : Int) * (a i : Int) ^ m)) := by
          rw [Int.mul_comm (finSumInt (fun i => (w i : Int) * (a i : Int) ^ (m + 1))) _,
              Int.mul_comm (finSumInt (fun i => (w i : Int) * (a i : Int) ^ m)) _]; omega
  rw [hexp] at hsum
  have hint : finSumInt (fun i => (w i : Int) * (a i : Int)) * finSumInt (fun i => (w i : Int) * (a i : Int) ^ m) ≤
      finSumInt (fun i => (w i : Int)) * finSumInt (fun i => (w i : Int) * (a i : Int) ^ (m + 1)) := by omega
  have hw0 : finSumInt (fun i => (w i : Int)) = (finSumNat w : Int) := (finSumNat_toInt w).symm
  have hw1 : finSumInt (fun i => (w i : Int) * (a i : Int)) = (finSumNat (fun i => w i * a i) : Int) := by
    rw [finSumNat_toInt]; apply finSumInt_congr; intro i; simp
  have hwm : finSumInt (fun i => (w i : Int) * (a i : Int) ^ m) = (finSumNat (fun i => w i * a i ^ m) : Int) := by
    rw [finSumNat_toInt]; apply finSumInt_congr; intro i; simp
  have hwm1 : finSumInt (fun i => (w i : Int) * (a i : Int) ^ (m + 1)) = (finSumNat (fun i => w i * a i ^ (m + 1)) : Int) := by
    rw [finSumNat_toInt]; apply finSumInt_congr; intro i; simp
  rw [hw0, hw1, hwm, hwm1] at hint
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using hint)

/-- Arbitrary-exponent weighted power-mean / Hölder inequality in pure `Nat` (all `m ≥ 1`):
    `(∑ w_i a_i)^m ≤ (∑ w_i)^{m-1} · (∑ w_i a_i^m)`. -/
theorem fin_weighted_holder_nat {n : Nat} (w a : Fin n → Nat) (m : Nat) (hm : 1 ≤ m) :
    (finSumNat (fun i => w i * a i)) ^ m ≤
    (finSumNat w) ^ (m - 1) * finSumNat (fun i => w i * a i ^ m) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one]
      exact Nat.le_refl _
    | succ k' =>
      have hk : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hih := ih hk
      have hcheb := fin_chebyshev_pow_subset w a (k' + 1)
      have hsub : k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 := by omega
      rw [Nat.pow_succ, hsub, Nat.pow_succ]
      calc (finSumNat (fun i => w i * a i)) ^ (k' + 1) * finSumNat (fun i => w i * a i)
          ≤ ((finSumNat w) ^ (k' + 1 - 1) * finSumNat (fun i => w i * a i ^ (k' + 1))) *
              finSumNat (fun i => w i * a i) := Nat.mul_le_mul_right _ hih
        _ = (finSumNat w) ^ (k' + 1 - 1) *
              (finSumNat (fun i => w i * a i) * finSumNat (fun i => w i * a i ^ (k' + 1))) := by ac_rfl
        _ ≤ (finSumNat w) ^ (k' + 1 - 1) *
              (finSumNat w * finSumNat (fun i => w i * a i ^ (k' + 2))) := Nat.mul_le_mul_left _ hcheb
        _ = (finSumNat w) ^ (k' + 1 - 1) * finSumNat w * finSumNat (fun i => w i * a i ^ (k' + 2)) := by ac_rfl

/-- Unweighted power-mean / Hölder inequality over `Fin n`:
    `(∑ a_i)^m ≤ n^{m-1} · ∑ a_i^m` for every `m ≥ 1`. -/
theorem fin_power_mean_nat {n : Nat} (a : Fin n → Nat) (m : Nat) (hm : 1 ≤ m) :
    (finSumNat a) ^ m ≤ n ^ (m - 1) * finSumNat (fun i => a i ^ m) := by
  have h := fin_weighted_holder_nat (fun _ => 1) a m hm
  have h1 : finSumNat (fun i : Fin n => 1 * a i) = finSumNat a := finSumNat_congr (fun i => Nat.one_mul (a i))
  have h2 : finSumNat (fun (_ : Fin n) => 1) = n := by rw [finSumNat_const, Nat.mul_one]
  have h3 : finSumNat (fun i : Fin n => 1 * a i ^ m) = finSumNat (fun i => a i ^ m) :=
    finSumNat_congr (fun i => Nat.one_mul _)
  rw [h1, h2, h3] at h
  exact h

/-! ## Section 3: Generic Exact Quadratic Ring `QuadInt D` (`ℤ[√D]`) -/

/-- Exact element `a + b√D` in `ℤ[√D]` for positive integer `D`. -/
structure QuadInt (D : Int) where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace QuadInt

def zero {D : Int} : QuadInt D := ⟨0, 0⟩
def one {D : Int} : QuadInt D := ⟨1, 0⟩
def ofInt {D : Int} (k : Int) : QuadInt D := ⟨k, 0⟩
def root {D : Int} : QuadInt D := ⟨0, 1⟩
def add {D : Int} (x y : QuadInt D) : QuadInt D := ⟨x.a + y.a, x.b + y.b⟩
def neg {D : Int} (x : QuadInt D) : QuadInt D := ⟨-x.a, -x.b⟩
def sub {D : Int} (x y : QuadInt D) : QuadInt D := ⟨x.a - y.a, x.b - y.b⟩
def mul {D : Int} (x y : QuadInt D) : QuadInt D :=
  ⟨x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance {D : Int} : Add (QuadInt D) := ⟨add⟩
instance {D : Int} : Neg (QuadInt D) := ⟨neg⟩
instance {D : Int} : Sub (QuadInt D) := ⟨sub⟩
instance {D : Int} : Mul (QuadInt D) := ⟨mul⟩

/-- Compact 2-branch algebraic predicate `a + b√D ≥ 0` (exact for every `D > 0`). -/
def Nonneg {D : Int} (x : QuadInt D) : Prop :=
  (0 ≤ x.a ∧ D * x.b * x.b ≤ x.a * x.a) ∨
  (0 ≤ x.b ∧ x.a * x.a ≤ D * x.b * x.b)

/-- Decidable Boolean test for `a + b√D ≥ 0`. -/
def isNonneg {D : Int} (x : QuadInt D) : Bool :=
  (decide (0 ≤ x.a) && decide (D * x.b * x.b ≤ x.a * x.a)) ||
  (decide (0 ≤ x.b) && decide (x.a * x.a ≤ D * x.b * x.b))

theorem isNonneg_iff {D : Int} (x : QuadInt D) : x.isNonneg = true ↔ x.Nonneg := by
  simp [isNonneg, Nonneg]

/-- Exact `x ≤ y` in `ℤ[√D]`. -/
def le {D : Int} (x y : QuadInt D) : Prop := (y - x).Nonneg

/-- Exact `x < y` in `ℤ[√D]`. -/
def lt {D : Int} (x y : QuadInt D) : Prop := (y - x).Nonneg ∧ x ≠ y

theorem mul_comm {D : Int} (x y : QuadInt D) : x * y = y * x := by
  show (⟨x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a⟩ : QuadInt D) =
       ⟨y.a * x.a + D * y.b * x.b, y.a * x.b + y.b * x.a⟩
  congr 1
  · have h1 : x.a * y.a = y.a * x.a := Int.mul_comm _ _
    have h2 : D * x.b * y.b = D * y.b * x.b := by ac_rfl
    omega
  · have h1 : x.a * y.b = y.b * x.a := Int.mul_comm _ _
    have h2 : x.b * y.a = y.a * x.b := Int.mul_comm _ _
    omega

private theorem expand_D_sum_sq (D r s : Int) :
    D * (r + s) * (r + s) = D * r * r + 2 * (D * r * s) + D * s * s := by
  have h1 : D * (r + s) = D * r + D * s := Int.mul_add D r s
  rw [h1, Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : D * s * r = D * r * s := by ac_rfl
  rw [h2]; omega

private theorem expand_sum_sq (p q : Int) :
    (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]; omega

/-- Every square in `ℤ[√D]` (`D ≥ 0`) is algebraically nonnegative. -/
theorem sq_nonneg {D : Int} (hD : 0 ≤ D) (x : QuadInt D) : (x * x).Nonneg := by
  left
  have h1 : 0 ≤ x.a * x.a := int_sq_nonneg x.a
  have h2 : 0 ≤ D * x.b * x.b := by rw [Int.mul_assoc]; exact Int.mul_nonneg hD (int_sq_nonneg x.b)
  have hxa : (x * x).a = x.a * x.a + D * x.b * x.b := rfl
  have hxb : (x * x).b = x.a * x.b + x.b * x.a := rfl
  rw [hxa, hxb]
  refine ⟨by omega, ?_⟩
  have hdiff : (x.a * x.a + D * x.b * x.b) * (x.a * x.a + D * x.b * x.b) -
      D * (x.a * x.b + x.b * x.a) * (x.a * x.b + x.b * x.a) =
      (x.a * x.a - D * x.b * x.b) * (x.a * x.a - D * x.b * x.b) := by
    rw [Int.mul_comm x.b x.a]
    have p1 : (x.a * x.a + D * x.b * x.b) * (x.a * x.a + D * x.b * x.b) =
        (x.a * x.a) * (x.a * x.a) + 2 * (D * (x.a * x.a) * (x.b * x.b)) + (D * x.b * x.b) * (D * x.b * x.b) := by
      rw [expand_sum_sq]
      have u1 : x.a * x.a * (D * x.b * x.b) = D * (x.a * x.a) * (x.b * x.b) := by ac_rfl
      rw [u1]
    have p2 : D * (x.a * x.b + x.a * x.b) * (x.a * x.b + x.a * x.b) =
        4 * (D * (x.a * x.a) * (x.b * x.b)) := by
      rw [expand_D_sum_sq]
      have u1 : D * (x.a * x.b) * (x.a * x.b) = D * (x.a * x.a) * (x.b * x.b) := by ac_rfl
      rw [u1]; omega
    have p3 : (x.a * x.a - D * x.b * x.b) * (x.a * x.a - D * x.b * x.b) =
        (x.a * x.a) * (x.a * x.a) - 2 * (D * (x.a * x.a) * (x.b * x.b)) + (D * x.b * x.b) * (D * x.b * x.b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have u1 : x.a * x.a * (D * x.b * x.b) = D * (x.a * x.a) * (x.b * x.b) := by ac_rfl
      have u2 : D * x.b * x.b * (x.a * x.a) = D * (x.a * x.a) * (x.b * x.b) := by ac_rfl
      rw [u1, u2]; omega
    rw [p1, p2, p3]; omega
  have hnn : 0 ≤ (x.a * x.a - D * x.b * x.b) * (x.a * x.a - D * x.b * x.b) := int_sq_nonneg _
  omega

/-- Exact norm-multiplicativity identity in `ℤ[√D]`. -/
theorem norm_mul {D : Int} (x y : QuadInt D) :
    (x * y).a * (x * y).a - D * (x * y).b * (x * y).b =
    (x.a * x.a - D * x.b * x.b) * (y.a * y.a - D * y.b * y.b) := by
  show (x.a * y.a + D * x.b * y.b) * (x.a * y.a + D * x.b * y.b) -
       D * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) =
       (x.a * x.a - D * x.b * x.b) * (y.a * y.a - D * y.b * y.b)
  have lhs1 : (x.a * y.a + D * x.b * y.b) * (x.a * y.a + D * x.b * y.b) =
      (x.a * x.a) * (y.a * y.a) + 2 * (D * x.a * x.b * y.a * y.b) +
      (D * x.b * x.b) * (D * y.b * y.b) := by
    rw [expand_sum_sq]
    have u1 : x.a * y.a * (x.a * y.a) = (x.a * x.a) * (y.a * y.a) := by ac_rfl
    have u2 : x.a * y.a * (D * x.b * y.b) = D * x.a * x.b * y.a * y.b := by ac_rfl
    have u3 : D * x.b * y.b * (D * x.b * y.b) = (D * x.b * x.b) * (D * y.b * y.b) := by ac_rfl
    rw [u1, u2, u3]
  have lhs2 : D * (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) =
      (x.a * x.a) * (D * y.b * y.b) + 2 * (D * x.a * x.b * y.a * y.b) +
      (D * x.b * x.b) * (y.a * y.a) := by
    rw [expand_D_sum_sq]
    have u1 : D * (x.a * y.b) * (x.a * y.b) = (x.a * x.a) * (D * y.b * y.b) := by ac_rfl
    have u2 : D * (x.a * y.b) * (x.b * y.a) = D * x.a * x.b * y.a * y.b := by ac_rfl
    have u3 : D * (x.b * y.a) * (x.b * y.a) = (D * x.b * x.b) * (y.a * y.a) := by ac_rfl
    rw [u1, u2, u3]
  have rhs : (x.a * x.a - D * x.b * x.b) * (y.a * y.a - D * y.b * y.b) =
      (x.a * x.a) * (y.a * y.a) - (x.a * x.a) * (D * y.b * y.b) -
      (D * x.b * x.b) * (y.a * y.a) + (D * x.b * x.b) * (D * y.b * y.b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [lhs1, lhs2, rhs]; omega

/-- Product of two algebraically nonnegative elements in `ℤ[√D]` (`D > 0`) is nonnegative. -/
theorem mul_nonneg {D : Int} (hD : 0 < D) {x y : QuadInt D}
    (hx : x.Nonneg) (hy : y.Nonneg) : (x * y).Nonneg := by
  have hD0 : 0 ≤ D := by omega
  have hnm := norm_mul x y
  rcases hx with ⟨hxa, hxn⟩ | ⟨hxb, hxn⟩ <;>
  rcases hy with ⟨hya, hyn⟩ | ⟨hyb, hyn⟩
  · left
    have hprod : 0 ≤ (x.a * x.a - D * x.b * x.b) * (y.a * y.a - D * y.b * y.b) :=
      Int.mul_nonneg (by omega) (by omega)
    have hsq : (D * x.b * y.b) * (D * x.b * y.b) ≤ (x.a * y.a) * (x.a * y.a) := by
      have e1 : (D * x.b * y.b) * (D * x.b * y.b) = (D * x.b * x.b) * (D * y.b * y.b) := by ac_rfl
      have e2 : (x.a * y.a) * (x.a * y.a) = (x.a * x.a) * (y.a * y.a) := by ac_rfl
      rw [e1, e2]
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_left hyn (by rw [Int.mul_assoc]; exact Int.mul_nonneg hD0 (int_sq_nonneg x.b)))
        (Int.mul_le_mul_of_nonneg_right hxn (int_sq_nonneg y.a))
    have habs := int_abs_le_of_sq_le (D * x.b * y.b) (x.a * y.a) (Int.mul_nonneg hxa hya) hsq
    exact ⟨by show 0 ≤ x.a * y.a + D * x.b * y.b; omega, by omega⟩
  · right
    have hprod : (x.a * x.a - D * x.b * x.b) * (y.a * y.a - D * y.b * y.b) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hsq : D * ((x.b * y.a) * (x.b * y.a)) ≤ D * ((x.a * y.b) * (x.a * y.b)) := by
      have e1 : D * ((x.b * y.a) * (x.b * y.a)) = (D * x.b * x.b) * (y.a * y.a) := by ac_rfl
      have e2 : D * ((x.a * y.b) * (x.a * y.b)) = (x.a * x.a) * (D * y.b * y.b) := by ac_rfl
      rw [e1, e2]
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_right hxn (int_sq_nonneg y.a))
        (Int.mul_le_mul_of_nonneg_left hyn (int_sq_nonneg x.a))
    have hsq' : (x.b * y.a) * (x.b * y.a) ≤ (x.a * y.b) * (x.a * y.b) :=
      int_le_of_mul_pos_left hD hsq
    have habs := int_abs_le_of_sq_le (x.b * y.a) (x.a * y.b) (Int.mul_nonneg hxa hyb) hsq'
    exact ⟨by show 0 ≤ x.a * y.b + x.b * y.a; omega, by omega⟩
  · rw [mul_comm]
    have hnm' := norm_mul y x
    right
    have hprod : (y.a * y.a - D * y.b * y.b) * (x.a * x.a - D * x.b * x.b) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hsq : D * ((y.b * x.a) * (y.b * x.a)) ≤ D * ((y.a * x.b) * (y.a * x.b)) := by
      have e1 : D * ((y.b * x.a) * (y.b * x.a)) = (D * y.b * y.b) * (x.a * x.a) := by ac_rfl
      have e2 : D * ((y.a * x.b) * (y.a * x.b)) = (y.a * y.a) * (D * x.b * x.b) := by ac_rfl
      rw [e1, e2]
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_right hyn (int_sq_nonneg x.a))
        (Int.mul_le_mul_of_nonneg_left hxn (int_sq_nonneg y.a))
    have hsq' : (y.b * x.a) * (y.b * x.a) ≤ (y.a * x.b) * (y.a * x.b) :=
      int_le_of_mul_pos_left hD hsq
    have habs := int_abs_le_of_sq_le (y.b * x.a) (y.a * x.b) (Int.mul_nonneg hya hxb) hsq'
    exact ⟨by show 0 ≤ y.a * x.b + y.b * x.a; omega, by omega⟩
  · left
    have hprod : 0 ≤ (x.a * x.a - D * x.b * x.b) * (y.a * y.a - D * y.b * y.b) :=
      Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hsq : (x.a * y.a) * (x.a * y.a) ≤ (D * x.b * y.b) * (D * x.b * y.b) := by
      have e1 : (x.a * y.a) * (x.a * y.a) = (x.a * x.a) * (y.a * y.a) := by ac_rfl
      have e2 : (D * x.b * y.b) * (D * x.b * y.b) = (D * x.b * x.b) * (D * y.b * y.b) := by ac_rfl
      rw [e1, e2]
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_left hyn (int_sq_nonneg x.a))
        (Int.mul_le_mul_of_nonneg_right hxn (by rw [Int.mul_assoc]; exact Int.mul_nonneg hD0 (int_sq_nonneg y.b)))
    have hDb : 0 ≤ D * x.b * y.b := by
      rw [Int.mul_assoc]; exact Int.mul_nonneg hD0 (Int.mul_nonneg hxb hyb)
    have habs := int_abs_le_of_sq_le (x.a * y.a) (D * x.b * y.b) hDb hsq
    exact ⟨by show 0 ≤ x.a * y.a + D * x.b * y.b; omega, by omega⟩

/-- Sum of two algebraically nonnegative elements in `ℤ[√D]` (`D ≥ 0`) is nonnegative. -/
theorem add_nonneg {D : Int} (hD : 0 ≤ D) {x y : QuadInt D}
    (hx : x.Nonneg) (hy : y.Nonneg) : (x + y).Nonneg := by
  have h1_add : ∀ p q r s : Int, 0 ≤ p → 0 ≤ q →
      D * r * r ≤ p * p → D * s * s ≤ q * q → D * (r + s) * (r + s) ≤ (p + q) * (p + q) := by
    intro p q r s hp hq hpr hqs
    have hsq : (D * r * s) * (D * r * s) ≤ (p * q) * (p * q) := by
      have e1 : (D * r * s) * (D * r * s) = (D * r * r) * (D * s * s) := by ac_rfl
      have e2 : (p * q) * (p * q) = (p * p) * (q * q) := by ac_rfl
      rw [e1, e2]
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_left hqs (by rw [Int.mul_assoc]; exact Int.mul_nonneg hD (int_sq_nonneg r)))
        (Int.mul_le_mul_of_nonneg_right hpr (int_sq_nonneg q))
    have habs := int_abs_le_of_sq_le (D * r * s) (p * q) (Int.mul_nonneg hp hq) hsq
    rw [expand_D_sum_sq, expand_sum_sq]; omega
  have h2_add : ∀ p q r s : Int, 0 ≤ r → 0 ≤ s →
      p * p ≤ D * r * r → q * q ≤ D * s * s → (p + q) * (p + q) ≤ D * (r + s) * (r + s) := by
    intro p q r s hr hs hpr hqs
    have hsq : (p * q) * (p * q) ≤ (D * r * s) * (D * r * s) := by
      have e1 : (p * q) * (p * q) = (p * p) * (q * q) := by ac_rfl
      have e2 : (D * r * s) * (D * r * s) = (D * r * r) * (D * s * s) := by ac_rfl
      rw [e1, e2]
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_left hqs (int_sq_nonneg p))
        (Int.mul_le_mul_of_nonneg_right hpr (by rw [Int.mul_assoc]; exact Int.mul_nonneg hD (int_sq_nonneg s)))
    have hDrs : 0 ≤ D * r * s := by rw [Int.mul_assoc]; exact Int.mul_nonneg hD (Int.mul_nonneg hr hs)
    have habs := int_abs_le_of_sq_le (p * q) (D * r * s) hDrs hsq
    rw [expand_D_sum_sq, expand_sum_sq]; omega
  have hmixed : ∀ (u v : QuadInt D),
      0 ≤ u.a → D * u.b * u.b ≤ u.a * u.a →
      0 ≤ v.b → v.a * v.a ≤ D * v.b * v.b → (u + v).Nonneg := by
    intro u v hua hun hvb hvn
    by_cases hnorm : D * (u.b + v.b) * (u.b + v.b) ≤ (u.a + v.a) * (u.a + v.a)
    · by_cases ha : 0 ≤ u.a + v.a
      · exact Or.inl ⟨ha, hnorm⟩
      · have hnorm_eq : D * (u.b + v.b) * (u.b + v.b) = (u.a + v.a) * (u.a + v.a) := by
          by_cases heq : D * (u.b + v.b) * (u.b + v.b) = (u.a + v.a) * (u.a + v.a)
          · exact heq
          · exfalso
            have hlt : D * (u.b + v.b) * (u.b + v.b) < (u.a + v.a) * (u.a + v.a) := by omega
            have hsq : (D * (-(u.b + v.b)) * u.b) * (D * (-(u.b + v.b)) * u.b) ≤
                ((-(u.a + v.a)) * u.a) * ((-(u.a + v.a)) * u.a) := by
              have e1 : (D * (-(u.b + v.b)) * u.b) * (D * (-(u.b + v.b)) * u.b) =
                        (D * (u.b + v.b) * (u.b + v.b)) * (D * u.b * u.b) := by
                have hn := Int.neg_mul_neg (u.b + v.b) (u.b + v.b)
                calc (D * (-(u.b + v.b)) * u.b) * (D * (-(u.b + v.b)) * u.b)
                    = D * ((-(u.b + v.b)) * (-(u.b + v.b))) * (D * u.b * u.b) := by ac_rfl
                  _ = (D * (u.b + v.b) * (u.b + v.b)) * (D * u.b * u.b) := by rw [hn]; ac_rfl
              have e2 : ((-(u.a + v.a)) * u.a) * ((-(u.a + v.a)) * u.a) =
                        ((u.a + v.a) * (u.a + v.a)) * (u.a * u.a) := by
                have hn := Int.neg_mul_neg (u.a + v.a) (u.a + v.a)
                calc ((-(u.a + v.a)) * u.a) * ((-(u.a + v.a)) * u.a)
                    = ((-(u.a + v.a)) * (-(u.a + v.a))) * (u.a * u.a) := by ac_rfl
                  _ = ((u.a + v.a) * (u.a + v.a)) * (u.a * u.a) := by rw [hn]
              rw [e1, e2]
              exact Int.le_trans
                (Int.mul_le_mul_of_nonneg_left hun (by rw [Int.mul_assoc]; exact Int.mul_nonneg hD (int_sq_nonneg _)))
                (Int.mul_le_mul_of_nonneg_right (by omega) (int_sq_nonneg u.a))
            have habs := int_abs_le_of_sq_le (D * (-(u.b + v.b)) * u.b) ((-(u.a + v.a)) * u.a)
              (Int.mul_nonneg (by omega) hua) hsq
            have e1 : D * (-v.b) * (-v.b) = D * (u.b + v.b) * (u.b + v.b) + 2 * (D * (-(u.b + v.b)) * u.b) + D * u.b * u.b := by
              have : -v.b = -(u.b + v.b) + u.b := by omega
              rw [this, expand_D_sum_sq]
              have t1 : D * (-(u.b + v.b)) * (-(u.b + v.b)) = D * (u.b + v.b) * (u.b + v.b) := by
                rw [Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc]
              rw [t1]
            have e2 : (-v.a) * (-v.a) = (u.a + v.a) * (u.a + v.a) + 2 * ((-(u.a + v.a)) * u.a) + u.a * u.a := by
              have : -v.a = -(u.a + v.a) + u.a := by omega
              rw [this, expand_sum_sq, Int.neg_mul_neg]
            rw [Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc] at e1
            rw [Int.neg_mul_neg] at e2
            omega
        have hb_nn : 0 ≤ u.b + v.b := by
          by_cases hbn : 0 ≤ u.b + v.b
          · exact hbn
          · exfalso
            have h1 : u.a * u.a < (-v.a) * (-v.a) := by
              have d : (-v.a) * (-v.a) - u.a * u.a = (-v.a - u.a) * (-v.a + u.a) := by
                rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u.a (-v.a)]; omega
              have := Int.mul_pos (show 0 < -v.a - u.a by omega) (show 0 < -v.a + u.a by omega)
              omega
            rw [Int.neg_mul_neg] at h1
            have h2 : D * v.b * v.b ≤ D * u.b * u.b := by
              have hm := Int.mul_le_mul (show v.b ≤ -u.b by omega) (show v.b ≤ -u.b by omega) hvb (by omega)
              have hmul : D * (v.b * v.b) ≤ D * ((-u.b) * (-u.b)) := Int.mul_le_mul_of_nonneg_left hm hD
              rw [Int.neg_mul_neg] at hmul
              rw [Int.mul_assoc, Int.mul_assoc]
              exact hmul
            omega
        exact Or.inr ⟨hb_nn, by show (u.a + v.a) * (u.a + v.a) ≤ D * (u.b + v.b) * (u.b + v.b); omega⟩
    · have hb_nn : 0 ≤ u.b + v.b := by
        by_cases hbn : 0 ≤ u.b + v.b
        · exact hbn
        · exfalso
          have hsq : ((-(u.a + v.a)) * v.a) * ((-(u.a + v.a)) * v.a) ≤
              (D * (-(u.b + v.b)) * v.b) * (D * (-(u.b + v.b)) * v.b) := by
            have e1 : ((-(u.a + v.a)) * v.a) * ((-(u.a + v.a)) * v.a) = ((u.a + v.a) * (u.a + v.a)) * (v.a * v.a) := by
              have hn := Int.neg_mul_neg (u.a + v.a) (u.a + v.a)
              calc ((-(u.a + v.a)) * v.a) * ((-(u.a + v.a)) * v.a)
                  = ((-(u.a + v.a)) * (-(u.a + v.a))) * (v.a * v.a) := by ac_rfl
                _ = ((u.a + v.a) * (u.a + v.a)) * (v.a * v.a) := by rw [hn]
            have e2 : (D * (-(u.b + v.b)) * v.b) * (D * (-(u.b + v.b)) * v.b) =
                      (D * (u.b + v.b) * (u.b + v.b)) * (D * v.b * v.b) := by
              have hn := Int.neg_mul_neg (u.b + v.b) (u.b + v.b)
              calc (D * (-(u.b + v.b)) * v.b) * (D * (-(u.b + v.b)) * v.b)
                  = D * ((-(u.b + v.b)) * (-(u.b + v.b))) * (D * v.b * v.b) := by ac_rfl
                _ = (D * (u.b + v.b) * (u.b + v.b)) * (D * v.b * v.b) := by rw [hn]; ac_rfl
            rw [e1, e2]
            exact Int.le_trans
              (Int.mul_le_mul_of_nonneg_left hvn (int_sq_nonneg _))
              (Int.mul_le_mul_of_nonneg_right (by omega) (by rw [Int.mul_assoc]; exact Int.mul_nonneg hD (int_sq_nonneg v.b)))
          have hDrs : 0 ≤ D * (-(u.b + v.b)) * v.b := by
            rw [Int.mul_assoc]; exact Int.mul_nonneg hD (Int.mul_nonneg (by omega) hvb)
          have habs := int_abs_le_of_sq_le ((-(u.a + v.a)) * v.a) (D * (-(u.b + v.b)) * v.b) hDrs hsq
          have e1 : D * (-u.b) * (-u.b) = D * (u.b + v.b) * (u.b + v.b) + 2 * (D * (-(u.b + v.b)) * v.b) + D * v.b * v.b := by
            have : -u.b = -(u.b + v.b) + v.b := by omega
            rw [this, expand_D_sum_sq]
            have t1 : D * (-(u.b + v.b)) * (-(u.b + v.b)) = D * (u.b + v.b) * (u.b + v.b) := by
              rw [Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc]
            rw [t1]
          have e2 : (-u.a) * (-u.a) = (u.a + v.a) * (u.a + v.a) + 2 * ((-(u.a + v.a)) * v.a) + v.a * v.a := by
            have : -u.a = -(u.a + v.a) + v.a := by omega
            rw [this, expand_sum_sq, Int.neg_mul_neg]
          rw [Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc] at e1
          rw [Int.neg_mul_neg] at e2
          omega
      exact Or.inr ⟨hb_nn, by show (u.a + v.a) * (u.a + v.a) ≤ D * (u.b + v.b) * (u.b + v.b); omega⟩
  rcases hx with ⟨hxa, hxn⟩ | ⟨hxb, hxn⟩ <;>
  rcases hy with ⟨hya, hyn⟩ | ⟨hyb, hyn⟩
  · exact Or.inl ⟨by show 0 ≤ x.a + y.a; omega, h1_add x.a y.a x.b y.b hxa hya hxn hyn⟩
  · exact hmixed x y hxa hxn hyb hyn
  · have hcomm : x + y = y + x := by
      show (⟨x.a + y.a, x.b + y.b⟩ : QuadInt D) = ⟨y.a + x.a, y.b + x.b⟩
      congr 1 <;> omega
    rw [hcomm]; exact hmixed y x hya hyn hxb hxn
  · exact Or.inr ⟨by show 0 ≤ x.b + y.b; omega, h2_add x.a y.a x.b y.b hxb hyb hxn hyn⟩

end QuadInt

abbrev QS2 := QuadInt 2
abbrev QS5 := QuadInt 5

/-! ## Section 4: Exact Rational Arithmetic `QRat` -/

/-- Exact rational number `num / den` with `den > 0`. -/
structure QRat where
  num : Int
  den : Nat
  hden : 0 < den
  deriving Repr

namespace QRat

def ofInt (k : Int) : QRat := ⟨k, 1, by decide⟩
def ofNat (k : Nat) : QRat := ⟨(k : Int), 1, by decide⟩
def zero : QRat := ofInt 0
def one : QRat := ofInt 1

def add (x y : QRat) : QRat :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.hden y.hden⟩

def neg (x : QRat) : QRat := ⟨-x.num, x.den, x.hden⟩
def sub (x y : QRat) : QRat := add x (neg y)

def mul (x y : QRat) : QRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

instance : Add QRat := ⟨add⟩
instance : Neg QRat := ⟨neg⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩

def Eqv (x y : QRat) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)
def Le (x y : QRat) : Prop := x.num * (y.den : Int) ≤ y.num * (x.den : Int)
def Lt (x y : QRat) : Prop := x.num * (y.den : Int) < y.num * (x.den : Int)

theorem le_refl (x : QRat) : x.Le x := Int.le_refl _

theorem le_trans {x y z : QRat} (hxy : x.Le y) (hyz : y.Le z) : x.Le z := by
  unfold Le at *
  have hy : (0 : Int) < (y.den : Int) := int_ofNat_pos y.hden
  have hx : (0 : Int) < (x.den : Int) := int_ofNat_pos x.hden
  have hz : (0 : Int) < (z.den : Int) := int_ofNat_pos z.hden
  have h1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hxy (by omega)
  have h2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hyz (by omega)
  have e1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
  have e2 : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by ac_rfl
  have e3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by ac_rfl
  rw [e1] at h1
  have h3 : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by omega
  exact int_le_of_mul_pos_right hy h3

theorem sq_nonneg (x : QRat) : zero.Le (x * x) := by
  unfold Le zero ofInt
  show 0 * ((x.den * x.den : Nat) : Int) ≤ (x.num * x.num) * 1
  simp only [Int.zero_mul, Int.mul_one]
  exact int_sq_nonneg x.num

end QRat

/-! ## Section 5: Finite Abelian Group `FinAbGroup` & Zero-Axiom Prime-Field Arithmetic -/

/-- Lightweight finite abelian group on `Fin N`. -/
structure FinAbGroup (N : Nat) where
  zero : Fin N
  add : Fin N → Fin N → Fin N
  neg : Fin N → Fin N
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace FinAbGroup

def sub {N : Nat} (G : FinAbGroup N) (a b : Fin N) : Fin N := G.add a (G.neg b)

theorem add_zero {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem neg_add {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_neg_cancel_right {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, G.add_neg, G.add_zero]

theorem neg_add_cancel_right {N : Nat} (G : FinAbGroup N) (a b : Fin N) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.neg_add, G.add_zero]

theorem neg_neg {N : Nat} (G : FinAbGroup N) (a : Fin N) : G.neg (G.neg a) = a := by
  have h1 : G.add (G.neg (G.neg a)) (G.add (G.neg a) a) = G.neg (G.neg a) := by
    rw [G.neg_add, G.add_zero]
  rw [← G.add_assoc, G.neg_add, G.zero_add] at h1
  exact h1.symm

theorem sumNat_translate {N : Nat} (G : FinAbGroup N) (a : Fin N) (f : Fin N → Nat) :
    finSumNat (fun x => f (G.add x a)) = finSumNat f :=
  finSumNat_bijective (fun x => G.add x a) (fun x => G.add x (G.neg a))
    (fun x => G.neg_add_cancel_right x a) (fun x => G.add_neg_cancel_right x a) f

theorem sumInt_translate {N : Nat} (G : FinAbGroup N) (a : Fin N) (f : Fin N → Int) :
    finSumInt (fun x => f (G.add x a)) = finSumInt f :=
  finSumInt_bijective (fun x => G.add x a) (fun x => G.add x (G.neg a))
    (fun x => G.neg_add_cancel_right x a) (fun x => G.add_neg_cancel_right x a) f

theorem sumNat_neg {N : Nat} (G : FinAbGroup N) (f : Fin N → Nat) :
    finSumNat (fun x => f (G.neg x)) = finSumNat f :=
  finSumNat_bijective G.neg G.neg G.neg_neg G.neg_neg f

theorem sumInt_neg {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    finSumInt (fun x => f (G.neg x)) = finSumInt f :=
  finSumInt_bijective G.neg G.neg G.neg_neg G.neg_neg f

/-- Canonical cyclic group `ℤ/Nℤ` for every `N > 0`. -/
def zmod (N : Nat) (hN : 0 < N) : FinAbGroup N where
  zero := ⟨0, hN⟩
  add a b := ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
  neg a := ⟨(N - a.val % N) % N, Nat.mod_lt _ hN⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp; rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext; dsimp
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
    have hle : a.val ≤ N := Nat.le_of_lt a.isLt
    rw [Nat.add_sub_of_le hle, Nat.mod_self]

end FinAbGroup

/-! ### Self-Contained Zero-Axiom Extended GCD & Prime-Field Inverses -/

/-- Self-contained Euclidean Bézout algorithm returning `(u, v)` with `a*u + b*v = gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := b % (a + 1)
    let q : Int := (b / (a + 1) : Nat)
    let (u, v) := extGcd r (a + 1)
    (v - q * u, u)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem extGcd_succ (a b : Nat) :
    extGcd (a + 1) b =
      let p := extGcd (b % (a + 1)) (a + 1)
      (p.2 - ((b / (a + 1) : Nat) : Int) * p.1, p.1) := by
  conv => lhs; unfold extGcd

/-- Exact Bézout identity: `(Nat.gcd a b : Int) = a * (extGcd a b).1 + b * (extGcd a b).2`. -/
theorem extGcd_spec (a b : Nat) :
    (Nat.gcd a b : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 := by
  match a with
  | 0 =>
    simp [extGcd]
  | a' + 1 =>
    have ih := extGcd_spec (b % (a' + 1)) (a' + 1)
    have hgcd : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) :=
      Nat.gcd_rec (a' + 1) b
    rw [hgcd, ih, extGcd_succ]
    dsimp only
    have hdiv : (b : Int) = ((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) + ((b % (a' + 1) : Nat) : Int) := by
      have hn : (a' + 1) * (b / (a' + 1)) + b % (a' + 1) = b := Nat.div_add_mod b (a' + 1)
      have hc : (((a' + 1) * (b / (a' + 1)) + b % (a' + 1) : Nat) : Int) = (b : Int) := congrArg Int.ofNat hn
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      exact hc.symm
    let x := (extGcd (b % (a' + 1)) (a' + 1)).1
    let y := (extGcd (b % (a' + 1)) (a' + 1)).2
    let q : Int := ((b / (a' + 1) : Nat) : Int)
    let r : Int := ((b % (a' + 1) : Nat) : Int)
    let m : Int := ((a' + 1 : Nat) : Int)
    show r * x + m * y = m * (y - q * x) + (b : Int) * x
    have h1 : m * (y - q * x) + (b : Int) * x = m * y + ((b : Int) - m * q) * x := by
      rw [Int.mul_sub, Int.sub_mul]
      have t1 : m * (q * x) = m * q * x := by ac_rfl
      rw [t1]; omega
    have h2 : (b : Int) - m * q = r := by dsimp only [m, q, r]; omega
    rw [h1, h2]; omega
termination_by a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a')

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

theorem isPrimeNat_pos {p : Nat} (hp : IsPrimeNat p) : 0 < p := by
  have := hp.1; omega

/-- If `gcd a p = 1` and `p ≥ 2`, there exists `b : Fin p` with `(a * b.val) % p = 1`. -/
theorem exists_mod_inv_of_coprime {p a : Nat} (hp : 2 ≤ p) (hcop : Nat.gcd a p = 1) :
    ∃ b : Fin p, (a * b.val) % p = 1 := by
  have hbez := extGcd_spec a p
  rw [hcop] at hbez
  let u := (extGcd a p).1
  let v := (extGcd a p).2
  let r : Int := u % (p : Int)
  have hr_nn : 0 ≤ r := Int.emod_nonneg u (by omega)
  have hr_lt : r < (p : Int) := Int.emod_lt_of_pos u (by omega)
  let b : Nat := r.toNat
  have hb_lt : b < p := by omega
  refine ⟨⟨b, hb_lt⟩, ?_⟩
  have hb_int : (b : Int) = r := Int.toNat_of_nonneg hr_nn
  have hq : (p : Int) * (u / (p : Int)) + r = u := Int.mul_ediv_add_emod u (p : Int)
  have h1 : (a : Int) * (b : Int) =
      1 + (-((a : Int) * (u / (p : Int)) + v)) * (p : Int) := by
    rw [hb_int]
    have hmul : (a : Int) * u = (a : Int) * ((p : Int) * (u / (p : Int))) + (a : Int) * r := by
      rw [← Int.mul_add, hq]
    have hre : (a : Int) * ((p : Int) * (u / (p : Int))) =
        ((a : Int) * (u / (p : Int))) * (p : Int) := by ac_rfl
    have hneg : (-((a : Int) * (u / (p : Int)) + v)) * (p : Int) =
        -((a : Int) * (u / (p : Int)) * (p : Int)) - (p : Int) * v := by
      rw [Int.neg_mul, Int.add_mul, Int.mul_comm v (p : Int)]; omega
    have hbez' : (1 : Int) = (a : Int) * u + (p : Int) * v := hbez
    rw [hneg, ← hre]
    omega
  have hmod1 : ((a : Int) * (b : Int)) % (p : Int) = 1 := by
    rw [h1, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by decide) (by omega)
  have hcast : (((a * b) % p : Nat) : Int) = ((a : Int) * (b : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
  rw [hmod1] at hcast
  exact Int.ofNat.inj hcast

theorem prime_coprime_of_lt {p a : Nat} (hp : IsPrimeNat p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  let g := Nat.gcd a p
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a p
  have hg_dvd_p : g ∣ p := Nat.gcd_dvd_right a p
  have hg_le_a : g ≤ a := Nat.le_of_dvd ha0 hg_dvd_a
  have hg_lt_p : g < p := Nat.lt_of_le_of_lt hg_le_a hap
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p ha0
  by_cases hg1 : g = 1
  · exact hg1
  · exfalso
    exact hp.2 g (by omega) hg_lt_p (Nat.mod_eq_zero_of_dvd hg_dvd_p)

/-- Every nonzero residue modulo a prime `p` has a multiplicative inverse in `Fin p`. -/
theorem prime_exists_inv {p : Nat} (hp : IsPrimeNat p) (a : Fin p) (ha : a.val ≠ 0) :
    ∃ b : Fin p, (a.val * b.val) % p = 1 :=
  exists_mod_inv_of_coprime hp.1 (prime_coprime_of_lt hp (by omega) a.isLt)

/-- Euclid's lemma for `IsPrimeNat`: if `p ∣ a * b` then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : a % p = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  · right
    have hp0 : 0 < p := isPrimeNat_pos hp
    have hcop : Nat.gcd (a % p) p = 1 :=
      prime_coprime_of_lt hp (by omega) (Nat.mod_lt a hp0)
    have hcop' : Nat.gcd a p = 1 := by
      have : Nat.gcd p a = Nat.gcd (a % p) p := Nat.gcd_rec p a
      rw [Nat.gcd_comm, this, hcop]
    obtain ⟨u, hu⟩ := exists_mod_inv_of_coprime hp.1 hcop'
    have h1 : (a * b) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h2 : b % p = ((a * u.val) * b) % p := by
      rw [Nat.mul_mod, hu, Nat.one_mul, Nat.mod_mod]
    have h3 : ((a * u.val) * b) % p = (u.val * (a * b)) % p := by congr 1; ac_rfl
    rw [h3, Nat.mul_mod, h1, Nat.mul_zero, Nat.zero_mod] at h2
    exact Nat.dvd_of_mod_eq_zero h2

end Wave9Frontier
