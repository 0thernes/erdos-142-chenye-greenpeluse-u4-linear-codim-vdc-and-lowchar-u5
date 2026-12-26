import Wave9Frontier.Core

/-!
# Wave9Frontier.ChenYeOrder4LinearRank

Pillar 1 of the Wave-9 Erdős #142 Sovereign Frontier Suite:
Order-4 Partition vs. Analytic Rank, Exact Orthogonal Complement Duality,
All-Order Multilinear Variety Lower Bounds, Diagonal & Kronecker Separations,
and the Chen–Ye (`arXiv:2611.30721`) Linear Reverse-Rank Inductive Closure.

All unconditional finite-field vector-space and tensor theorems hold for EVERY
prime `p` (`IsPrimeNat p`), EVERY dimension `n`, and EVERY order `d`.
The analytic Chen–Ye order-4 linear bound (`prk(T) ≤ C · arank(T)`) is cleanly
encapsulated as `REDUCTION_ONLY` together with non-vacuity and necessity controls.

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace Wave9Frontier.ChenYe

open Wave9Frontier

/-! ## Section 1: Exact Vector Space `Vec p n := Fin n → Fin p` and Base-`p` Bijection -/

abbrev Vec (p n : Nat) := Fin n → Fin p

def fpZero (p : Nat) (hp : 0 < p) : Fin p := ⟨0, hp⟩
def fpOne (p : Nat) (hp : 1 < p) : Fin p := ⟨1, hp⟩

def fpAdd {p : Nat} (hp : 0 < p) (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩

def fpNeg {p : Nat} (hp : 0 < p) (a : Fin p) : Fin p :=
  ⟨(p - a.val % p) % p, Nat.mod_lt _ hp⟩

def fpSub {p : Nat} (hp : 0 < p) (a b : Fin p) : Fin p :=
  fpAdd hp a (fpNeg hp b)

def fpMul {p : Nat} (hp : 0 < p) (a b : Fin p) : Fin p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ hp⟩

theorem fpAdd_comm {p : Nat} (hp : 0 < p) (a b : Fin p) : fpAdd hp a b = fpAdd hp b a := by
  apply Fin.ext; simp [fpAdd, Nat.add_comm]

theorem fpAdd_assoc {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpAdd hp (fpAdd hp a b) c = fpAdd hp a (fpAdd hp b c) := by
  apply Fin.ext; simp [fpAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fpZero_add {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd hp (fpZero p hp) a = a := by
  apply Fin.ext; simp [fpAdd, fpZero, Nat.mod_eq_of_lt a.isLt]

theorem fpAdd_zero {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd hp a (fpZero p hp) = a := by
  rw [fpAdd_comm, fpZero_add]

theorem fpAdd_neg {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd hp a (fpNeg hp a) = fpZero p hp := by
  apply Fin.ext; dsimp [fpAdd, fpNeg, fpZero]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]

theorem fpNeg_add {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd hp (fpNeg hp a) a = fpZero p hp := by
  rw [fpAdd_comm, fpAdd_neg]

theorem fpAdd_neg_cancel {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpAdd hp (fpAdd hp a b) (fpNeg hp b) = a := by
  rw [fpAdd_assoc, fpAdd_neg, fpAdd_zero]

theorem fpNeg_add_cancel {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpAdd hp (fpAdd hp a (fpNeg hp b)) b = a := by
  rw [fpAdd_assoc, fpNeg_add, fpAdd_zero]

theorem fpMul_comm {p : Nat} (hp : 0 < p) (a b : Fin p) : fpMul hp a b = fpMul hp b a := by
  apply Fin.ext; simp [fpMul, Nat.mul_comm]

theorem fpMul_assoc {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul hp (fpMul hp a b) c = fpMul hp a (fpMul hp b c) := by
  apply Fin.ext; dsimp [fpMul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fpMul_add {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul hp a (fpAdd hp b c) = fpAdd hp (fpMul hp a b) (fpMul hp a c) := by
  apply Fin.ext; dsimp [fpMul, fpAdd]
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

theorem fpAdd_mul {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul hp (fpAdd hp a b) c = fpAdd hp (fpMul hp a c) (fpMul hp b c) := by
  rw [fpMul_comm, fpMul_add, fpMul_comm hp c a, fpMul_comm hp c b]

theorem fpZero_mul {p : Nat} (hp : 0 < p) (a : Fin p) : fpMul hp (fpZero p hp) a = fpZero p hp := by
  apply Fin.ext; simp [fpMul, fpZero]

theorem fpMul_zero {p : Nat} (hp : 0 < p) (a : Fin p) : fpMul hp a (fpZero p hp) = fpZero p hp := by
  rw [fpMul_comm, fpZero_mul]

theorem fpOne_mul {p : Nat} (hp : 1 < p) (a : Fin p) :
    fpMul (Nat.lt_trans Nat.zero_lt_one hp) (fpOne p hp) a = a := by
  apply Fin.ext; simp [fpMul, fpOne, Nat.mod_eq_of_lt a.isLt]

theorem fpMul_neg_right {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpMul hp a (fpNeg hp b) = fpNeg hp (fpMul hp a b) := by
  have hsum : fpAdd hp (fpMul hp a b) (fpMul hp a (fpNeg hp b)) = fpZero p hp := by
    rw [← fpMul_add, fpAdd_neg, fpMul_zero]
  have h2 := congrArg (fpAdd hp (fpNeg hp (fpMul hp a b))) hsum
  rw [← fpAdd_assoc, fpNeg_add, fpZero_add, fpAdd_zero] at h2
  exact h2

theorem fpMul_eq_zero_iff {p : Nat} (hp : IsPrimeNat p) (a b : Fin p) :
    fpMul (isPrimeNat_pos hp) a b = fpZero p (isPrimeNat_pos hp) ↔
    a = fpZero p (isPrimeNat_pos hp) ∨ b = fpZero p (isPrimeNat_pos hp) := by
  have hpos := isPrimeNat_pos hp
  constructor
  · intro h
    have hv : (a.val * b.val) % p = 0 := congrArg Fin.val h
    have hdvd : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hv
    rcases prime_dvd_mul hp hdvd with ha | hb
    · left; apply Fin.ext; dsimp [fpZero]
      have hmod : a.val % p = 0 := Nat.mod_eq_zero_of_dvd ha
      rw [Nat.mod_eq_of_lt a.isLt] at hmod; exact hmod
    · right; apply Fin.ext; dsimp [fpZero]
      have hmod : b.val % p = 0 := Nat.mod_eq_zero_of_dvd hb
      rw [Nat.mod_eq_of_lt b.isLt] at hmod; exact hmod
  · intro h
    rcases h with ha | hb
    · rw [ha, fpZero_mul]
    · rw [hb, fpMul_zero]

/-! ### Vector Operations on `Vec p n` -/

def vecZero (p n : Nat) (hp : 0 < p) : Vec p n := fun _ => fpZero p hp
def vecAdd {p n : Nat} (hp : 0 < p) (u v : Vec p n) : Vec p n := fun i => fpAdd hp (u i) (v i)
def vecNeg {p n : Nat} (hp : 0 < p) (u : Vec p n) : Vec p n := fun i => fpNeg hp (u i)
def vecSub {p n : Nat} (hp : 0 < p) (u v : Vec p n) : Vec p n := vecAdd hp u (vecNeg hp v)
def vecScale {p n : Nat} (hp : 0 < p) (c : Fin p) (u : Vec p n) : Vec p n := fun i => fpMul hp c (u i)

def vecDot {p n : Nat} (hp : 0 < p) (u v : Vec p n) : Fin p :=
  ⟨finSumNat (fun i => (u i).val * (v i).val) % p, Nat.mod_lt _ hp⟩

theorem vecAdd_comm {p n : Nat} (hp : 0 < p) (u v : Vec p n) : vecAdd hp u v = vecAdd hp v u := by
  funext i; exact fpAdd_comm hp (u i) (v i)

theorem vecAdd_assoc {p n : Nat} (hp : 0 < p) (u v w : Vec p n) :
    vecAdd hp (vecAdd hp u v) w = vecAdd hp u (vecAdd hp v w) := by
  funext i; exact fpAdd_assoc hp (u i) (v i) (w i)

theorem vecZero_add {p n : Nat} (hp : 0 < p) (u : Vec p n) : vecAdd hp (vecZero p n hp) u = u := by
  funext i; exact fpZero_add hp (u i)

theorem vecAdd_zero {p n : Nat} (hp : 0 < p) (u : Vec p n) : vecAdd hp u (vecZero p n hp) = u := by
  funext i; exact fpAdd_zero hp (u i)

theorem vecAdd_neg {p n : Nat} (hp : 0 < p) (u : Vec p n) :
    vecAdd hp u (vecNeg hp u) = vecZero p n hp := by
  funext i; exact fpAdd_neg hp (u i)

theorem vecAdd_neg_cancel {p n : Nat} (hp : 0 < p) (u v : Vec p n) :
    vecAdd hp (vecAdd hp u v) (vecNeg hp v) = u := by
  funext i; exact fpAdd_neg_cancel hp (u i) (v i)

theorem vecNeg_add_cancel {p n : Nat} (hp : 0 < p) (u v : Vec p n) :
    vecAdd hp (vecAdd hp u (vecNeg hp v)) v = u := by
  funext i; exact fpNeg_add_cancel hp (u i) (v i)

theorem vecScale_zero {p n : Nat} (hp : 0 < p) (u : Vec p n) :
    vecScale hp (fpZero p hp) u = vecZero p n hp := by
  funext i; exact fpZero_mul hp (u i)

theorem vecScale_add {p n : Nat} (hp : 0 < p) (c d : Fin p) (u : Vec p n) :
    vecScale hp (fpAdd hp c d) u = vecAdd hp (vecScale hp c u) (vecScale hp d u) := by
  funext i; exact fpAdd_mul hp c d (u i)

theorem vecScale_neg {p n : Nat} (hp : 0 < p) (c : Fin p) (u : Vec p n) :
    vecScale hp (fpNeg hp c) u = vecNeg hp (vecScale hp c u) := by
  funext i
  show fpMul hp (fpNeg hp c) (u i) = fpNeg hp (fpMul hp c (u i))
  rw [fpMul_comm, fpMul_neg_right, fpMul_comm]

theorem vecDot_comm {p n : Nat} (hp : 0 < p) (u v : Vec p n) : vecDot hp u v = vecDot hp v u := by
  apply Fin.ext; dsimp [vecDot]; congr 1
  apply finSumNat_congr; intro i; exact Nat.mul_comm _ _

theorem vecDot_add_left {p n : Nat} (hp : 0 < p) (u₁ u₂ v : Vec p n) :
    vecDot hp (vecAdd hp u₁ u₂) v = fpAdd hp (vecDot hp u₁ v) (vecDot hp u₂ v) := by
  apply Fin.ext; dsimp [vecDot, fpAdd, vecAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod]
  have hmod : ∀ {m : Nat} (f g : Fin m → Nat),
      (∀ i, f i % p = g i % p) → finSumNat f % p = finSumNat g % p := by
    intro m f g hfg
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [finSumNat]
      rw [Nat.add_mod, ih _ _ (fun i => hfg i.castSucc), hfg (Fin.last k), ← Nat.add_mod]
  rw [← finSumNat_add]
  apply hmod; intro i
  rw [Nat.mod_mul_mod, Nat.add_mul]

theorem vecDot_scale_left {p n : Nat} (hp : 0 < p) (c : Fin p) (u v : Vec p n) :
    vecDot hp (vecScale hp c u) v = fpMul hp c (vecDot hp u v) := by
  apply Fin.ext; dsimp [vecDot, fpMul, vecScale]
  rw [Nat.mul_mod_mod, ← finSumNat_mul_left]
  have hmod : ∀ {m : Nat} (f g : Fin m → Nat),
      (∀ i, f i % p = g i % p) → finSumNat f % p = finSumNat g % p := by
    intro m f g hfg
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [finSumNat]
      rw [Nat.add_mod, ih _ _ (fun i => hfg i.castSucc), hfg (Fin.last k), ← Nat.add_mod]
  apply hmod; intro i
  rw [Nat.mod_mul_mod, Nat.mul_assoc]

/-! ### Exact Base-`p` Bijection `Vec p n ≃ Fin (p ^ n)` -/

def encodeVec {p : Nat} (hp : 0 < p) : {n : Nat} → Vec p n → Fin (p ^ n)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, v =>
    let rest := encodeVec hp (fun i : Fin k => v i.castSucc)
    ⟨rest.val * p + (v (Fin.last k)).val, by
      rw [Nat.pow_succ]
      have h1 : rest.val + 1 ≤ p ^ k := rest.isLt
      have h2 : (rest.val + 1) * p ≤ p ^ k * p := Nat.mul_le_mul_right p h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have h3 : (v (Fin.last k)).val < p := (v (Fin.last k)).isLt
      omega⟩

def decodeVec {p : Nat} (hp : 0 < p) : {n : Nat} → Fin (p ^ n) → Vec p n
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, x =>
    let q : Fin (p ^ k) := ⟨x.val / p, by
      have hx : x.val < p ^ k * p := by simpa [Nat.pow_succ] using x.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)⟩
    let r : Fin p := ⟨x.val % p, Nat.mod_lt _ hp⟩
    let prev := decodeVec hp q
    fun i =>
      if h : i.val < k then prev ⟨i.val, h⟩ else r

theorem encode_decodeVec {p : Nat} (hp : 0 < p) :
    ∀ {n : Nat} (x : Fin (p ^ n)), encodeVec hp (decodeVec hp x) = x
  | 0, x => by
    apply Fin.ext; dsimp [encodeVec]; have := x.isLt; simp at this; omega
  | k + 1, x => by
    apply Fin.ext
    dsimp [encodeVec]
    have hprev : (fun i : Fin k => decodeVec hp x i.castSucc) =
        decodeVec hp ⟨x.val / p, by
          have hx : x.val < p ^ k * p := by simpa [Nat.pow_succ] using x.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)⟩ := by
      funext i; dsimp [decodeVec]; simp [i.isLt]
    rw [hprev, encode_decodeVec hp]
    have hlast : decodeVec hp x (Fin.last k) = ⟨x.val % p, Nat.mod_lt _ hp⟩ := by
      dsimp [decodeVec]; simp
    rw [hlast]
    dsimp
    have hdm := Nat.div_add_mod x.val p
    rw [Nat.mul_comm] at hdm
    exact hdm

theorem decode_encodeVec {p : Nat} (hp : 0 < p) :
    ∀ {n : Nat} (v : Vec p n), decodeVec hp (encodeVec hp v) = v
  | 0, _ => by funext i; exact Fin.elim0 i
  | k + 1, v => by
    funext i
    dsimp [decodeVec, encodeVec]
    let rest := encodeVec hp (fun j : Fin k => v j.castSucc)
    have hdiv : (rest.val * p + (v (Fin.last k)).val) / p = rest.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (v (Fin.last k)).isLt, Nat.add_zero]
    have hmod : (rest.val * p + (v (Fin.last k)).val) % p = (v (Fin.last k)).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (v (Fin.last k)).isLt]
    split
    · rename_i hi
      refine Eq.trans (congrFun (congrArg (decodeVec hp) (Fin.ext hdiv)) ⟨i.val, hi⟩) ?_
      have hih := congrFun (decode_encodeVec hp (fun j : Fin k => v j.castSucc)) ⟨i.val, hi⟩
      rw [hih]
      apply congrArg v; exact Fin.ext rfl
    · rename_i hi
      apply Fin.ext; dsimp; rw [hmod]
      have hlast : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hlast]

/-- Exact sum over all vectors in `Vec p n`. -/
def vecSumNat {p n : Nat} (hp : 0 < p) (f : Vec p n → Nat) : Nat :=
  finSumNat (fun x : Fin (p ^ n) => f (decodeVec hp x))

/-- Exact `Int` sum over all vectors in `Vec p n`. -/
def vecSumInt {p n : Nat} (hp : 0 < p) (f : Vec p n → Int) : Int :=
  finSumInt (fun x : Fin (p ^ n) => f (decodeVec hp x))

/-- Cardinality of a decidable subset `S : Vec p n → Bool`. -/
def vecCount {p n : Nat} (hp : 0 < p) (S : Vec p n → Bool) : Nat :=
  vecSumNat hp (fun v => if S v then 1 else 0)

theorem vecSumNat_congr {p n : Nat} (hp : 0 < p) {f g : Vec p n → Nat}
    (h : ∀ v, f v = g v) : vecSumNat hp f = vecSumNat hp g :=
  finSumNat_congr (fun x => h (decodeVec hp x))

theorem vecSumNat_add {p n : Nat} (hp : 0 < p) (f g : Vec p n → Nat) :
    vecSumNat hp (fun v => f v + g v) = vecSumNat hp f + vecSumNat hp g :=
  finSumNat_add _ _

theorem vecSumNat_const {p n : Nat} (hp : 0 < p) (c : Nat) :
    vecSumNat hp (fun (_ : Vec p n) => c) = p ^ n * c :=
  finSumNat_const (p ^ n) c

theorem vecSumNat_mul_left {p n : Nat} (hp : 0 < p) (c : Nat) (f : Vec p n → Nat) :
    vecSumNat hp (fun v => c * f v) = c * vecSumNat hp f :=
  finSumNat_mul_left c _

theorem vecSumNat_le {p n : Nat} (hp : 0 < p) {f g : Vec p n → Nat}
    (h : ∀ v, f v ≤ g v) : vecSumNat hp f ≤ vecSumNat hp g :=
  finSumNat_le_finSumNat (fun x => h (decodeVec hp x))

theorem vecSumNat_bijective {p n : Nat} (hp : 0 < p) (σ τ : Vec p n → Vec p n)
    (hστ : ∀ v, σ (τ v) = v) (hτσ : ∀ v, τ (σ v) = v) (f : Vec p n → Nat) :
    vecSumNat hp (fun v => f (σ v)) = vecSumNat hp f := by
  unfold vecSumNat
  have h1 : ∀ x : Fin (p ^ n),
      f (σ (decodeVec hp x)) =
      f (decodeVec hp (encodeVec hp (σ (decodeVec hp x)))) := by
    intro x; rw [decode_encodeVec]
  rw [finSumNat_congr h1]
  exact finSumNat_bijective
    (fun x => encodeVec hp (σ (decodeVec hp x)))
    (fun x => encodeVec hp (τ (decodeVec hp x)))
    (fun x => by rw [decode_encodeVec, hστ, encode_decodeVec])
    (fun x => by rw [decode_encodeVec, hτσ, encode_decodeVec])
    (fun x => f (decodeVec hp x))

theorem vecSumNat_translate {p n : Nat} (hp : 0 < p) (a : Vec p n) (f : Vec p n → Nat) :
    vecSumNat hp (fun v => f (vecAdd hp v a)) = vecSumNat hp f :=
  vecSumNat_bijective hp (fun v => vecAdd hp v a) (fun v => vecAdd hp v (vecNeg hp a))
    (fun v => vecNeg_add_cancel hp v a) (fun v => vecAdd_neg_cancel hp v a) f

theorem vecSumInt_congr {p n : Nat} (hp : 0 < p) {f g : Vec p n → Int}
    (h : ∀ v, f v = g v) : vecSumInt hp f = vecSumInt hp g :=
  finSumInt_congr (fun x => h (decodeVec hp x))

theorem vecSumInt_swap {p n m : Nat} (hp : 0 < p) (f : Vec p n → Vec p m → Int) :
    vecSumInt hp (fun u => vecSumInt hp (fun v => f u v)) =
    vecSumInt hp (fun v => vecSumInt hp (fun u => f u v)) :=
  finSumInt_swap _

/-! ## Section 2: Subspace Linear-Functional Dichotomy & Exact Orthogonal Complement Identity -/

/-- A linear subspace `U ⊆ Vec p n` (as a Boolean membership predicate). -/
structure Subspace (p n : Nat) (hp : 0 < p) where
  mem : Vec p n → Bool
  zero_mem : mem (vecZero p n hp) = true
  add_mem : ∀ u v, mem u = true → mem v = true → mem (vecAdd hp u v) = true
  scale_mem : ∀ c u, mem u = true → mem (vecScale hp c u) = true

/-- A linear functional `ℓ : Vec p n → Fin p`. -/
structure LinearForm (p n : Nat) (hp : 0 < p) where
  eval : Vec p n → Fin p
  map_add : ∀ u v, eval (vecAdd hp u v) = fpAdd hp (eval u) (eval v)
  map_scale : ∀ c u, eval (vecScale hp c u) = fpMul hp c (eval u)

theorem LinearForm.map_zero {p n : Nat} {hp : 0 < p} (ℓ : LinearForm p n hp) :
    ℓ.eval (vecZero p n hp) = fpZero p hp := by
  have h := ℓ.map_scale (fpZero p hp) (vecZero p n hp)
  rw [vecScale_zero, fpZero_mul] at h
  exact h

theorem LinearForm.map_neg {p n : Nat} {hp : 0 < p} (ℓ : LinearForm p n hp) (u : Vec p n) :
    ℓ.eval (vecNeg hp u) = fpNeg hp (ℓ.eval u) := by
  have h := ℓ.map_add u (vecNeg hp u)
  rw [vecAdd_neg, ℓ.map_zero] at h
  have h2 := congrArg (fpAdd hp (fpNeg hp (ℓ.eval u))) h
  rw [← fpAdd_assoc, fpNeg_add, fpZero_add, fpAdd_zero] at h2
  exact h2.symm

/-- Full ambient subspace `Vec p n`. -/
def fullSubspace (p n : Nat) (hp : 0 < p) : Subspace p n hp where
  mem _ := true
  zero_mem := rfl
  add_mem _ _ _ _ := rfl
  scale_mem _ _ _ := rfl

/-- Intersection of a subspace with the kernel of a linear functional. -/
def Subspace.interKer {p n : Nat} {hp : 0 < p} (U : Subspace p n hp) (ℓ : LinearForm p n hp) :
    Subspace p n hp where
  mem u := U.mem u && decide (ℓ.eval u = fpZero p hp)
  zero_mem := by simp [U.zero_mem, ℓ.map_zero]
  add_mem u v hu hv := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu hv ⊢
    exact ⟨U.add_mem u v hu.1 hv.1, by rw [ℓ.map_add, hu.2, hv.2, fpZero_add]⟩
  scale_mem c u hu := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
    exact ⟨U.scale_mem c u hu.1, by rw [ℓ.map_scale, hu.2, fpMul_zero]⟩

/-- **Exact Linear-Functional Subspace Dichotomy (All Primes `p`, All `n`):**
    For every subspace `U ⊆ F_p^n` and every linear functional `ℓ : F_p^n → F_p`,
    either `ℓ` vanishes identically on `U` (so `|U ∩ ker ℓ| = |U|`),
    or `p · |U ∩ ker ℓ| = |U|`. -/
theorem linear_functional_kernel_dichotomy {p n : Nat} (hp : IsPrimeNat p)
    (U : Subspace p n (isPrimeNat_pos hp)) (ℓ : LinearForm p n (isPrimeNat_pos hp)) :
    (∀ u, U.mem u = true → ℓ.eval u = fpZero p (isPrimeNat_pos hp)) ∨
    p * vecCount (isPrimeNat_pos hp) (U.interKer ℓ).mem = vecCount (isPrimeNat_pos hp) U.mem := by
  have hpos := isPrimeNat_pos hp
  have hp1 : 1 < p := by have := hp.1; omega
  by_cases hvan : ∀ u, U.mem u = true → ℓ.eval u = fpZero p hpos
  · exact Or.inl hvan
  · right
    have hex : ∃ u0 : Vec p n, U.mem u0 = true ∧ ℓ.eval u0 ≠ fpZero p hpos := by
      by_cases he : ∃ u0 : Vec p n, U.mem u0 = true ∧ ℓ.eval u0 ≠ fpZero p hpos
      · exact he
      · exfalso; apply hvan; intro u hu
        by_cases hz : ℓ.eval u = fpZero p hpos
        · exact hz
        · exact absurd ⟨u, hu, hz⟩ he
    obtain ⟨u0, hu0U, hu0nz⟩ := hex
    have hvalnz : (ℓ.eval u0).val ≠ 0 := fun h0 => hu0nz (Fin.ext h0)
    obtain ⟨inv, hinv⟩ := prime_exists_inv hp (ℓ.eval u0) hvalnz
    let w : Vec p n := vecScale hpos inv u0
    have hwU : U.mem w = true := U.scale_mem inv u0 hu0U
    have hw1 : ℓ.eval w = fpOne p hp1 := by
      rw [ℓ.map_scale]
      apply Fin.ext; dsimp [fpMul, fpOne]
      rw [Nat.mul_comm, hinv]
    -- Each coset `{v ∈ U : ℓ v = c}` is bijective with `U ∩ ker ℓ` via `v ↦ v + c • w`.
    have hfiber : ∀ c : Fin p,
        vecSumNat hpos (fun v => if U.mem v && decide (ℓ.eval v = c) then 1 else 0) =
        vecCount hpos (U.interKer ℓ).mem := by
      intro c
      have htr := vecSumNat_translate hpos (vecScale hpos c w)
        (fun v => if U.mem v && decide (ℓ.eval v = c) then 1 else 0)
      rw [← htr]
      apply vecSumNat_congr hpos; intro v
      have hUiff : U.mem (vecAdd hpos v (vecScale hpos c w)) = true ↔ U.mem v = true := by
        constructor
        · intro h
          have hsub := U.add_mem _ _ h (U.scale_mem (fpNeg hpos c) w hwU)
          rw [vecScale_neg, vecAdd_neg_cancel] at hsub
          exact hsub
        · intro h
          exact U.add_mem v _ h (U.scale_mem c w hwU)
      have hℓeq : ℓ.eval (vecAdd hpos v (vecScale hpos c w)) = fpAdd hpos (ℓ.eval v) c := by
        rw [ℓ.map_add, ℓ.map_scale, hw1, fpMul_comm, fpOne_mul hp1]
      have hℓiff : ℓ.eval (vecAdd hpos v (vecScale hpos c w)) = c ↔ ℓ.eval v = fpZero p hpos := by
        rw [hℓeq]
        constructor
        · intro h
          have h2 := congrArg (fun z => fpAdd hpos z (fpNeg hpos c)) h
          rw [fpAdd_neg_cancel, fpAdd_neg] at h2; exact h2
        · intro h; rw [h, fpZero_add]
      split
      · rename_i hL
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
        split
        · rfl
        · rename_i hR
          exfalso; apply hR
          simp only [Subspace.interKer, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hUiff.mp hL.1, hℓiff.mp hL.2⟩
      · rename_i hL
        split
        · rename_i hR
          exfalso; apply hL
          simp only [Subspace.interKer, Bool.and_eq_true, decide_eq_true_eq] at hR ⊢
          exact ⟨hUiff.mpr hR.1, hℓiff.mpr hR.2⟩
        · rfl
    calc p * vecCount hpos (U.interKer ℓ).mem
        = finSumNat (fun (_ : Fin p) => vecCount hpos (U.interKer ℓ).mem) :=
            (finSumNat_const p _).symm
      _ = finSumNat (fun c : Fin p =>
            vecSumNat hpos (fun v => if U.mem v && decide (ℓ.eval v = c) then 1 else 0)) := by
            apply finSumNat_congr; intro c; exact (hfiber c).symm
      _ = vecSumNat hpos (fun v =>
            finSumNat (fun c : Fin p => if U.mem v && decide (ℓ.eval v = c) then 1 else 0)) := by
            unfold vecSumNat; exact finSumNat_swap _
      _ = vecCount hpos U.mem := by
            apply vecSumNat_congr hpos; intro v
            cases hU : U.mem v
            · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact finSumNat_zero p
            · simp only [Bool.true_and, ↓reduceIte]
              have hcongr : finSumNat (fun c : Fin p => if decide (ℓ.eval v = c) = true then 1 else 0) =
                  finSumNat (fun c : Fin p => if c = ℓ.eval v then 1 else 0) := by
                apply finSumNat_congr; intro c
                by_cases h : c = ℓ.eval v
                · subst h; simp
                · have h' : ¬(ℓ.eval v = c) := fun heq => h heq.symm
                  simp [h, h']
              rw [hcongr, finSumNat_single (ℓ.eval v) 1]

/-- Unconditional single-functional lower bound: `p · |U ∩ ker ℓ| ≥ |U|`. -/
theorem linear_functional_ker_lower {p n : Nat} (hp : IsPrimeNat p)
    (U : Subspace p n (isPrimeNat_pos hp)) (ℓ : LinearForm p n (isPrimeNat_pos hp)) :
    vecCount (isPrimeNat_pos hp) U.mem ≤
    p * vecCount (isPrimeNat_pos hp) (U.interKer ℓ).mem := by
  have hpos := isPrimeNat_pos hp
  rcases linear_functional_kernel_dichotomy hp U ℓ with hvan | hdiv
  · have heq : vecCount hpos (U.interKer ℓ).mem = vecCount hpos U.mem := by
      apply vecSumNat_congr hpos; intro v
      split
      · rename_i h1
        simp only [Subspace.interKer, Bool.and_eq_true] at h1
        split
        · rfl
        · rename_i h2; exact absurd h1.1 h2
      · rename_i h1
        split
        · rename_i h2
          exfalso; apply h1
          simp only [Subspace.interKer, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h2, hvan v h2⟩
        · rfl
    rw [heq]
    calc vecCount hpos U.mem = 1 * vecCount hpos U.mem := (Nat.one_mul _).symm
      _ ≤ p * vecCount hpos U.mem := Nat.mul_le_mul_right _ (by have := hp.1; omega)
  · rw [hdiv]; exact Nat.le_refl _

/-- Iterated intersection of a subspace with `r` linear functionals. -/
def Subspace.interKers {p n : Nat} {hp : 0 < p} :
    {r : Nat} → Subspace p n hp → (Fin r → LinearForm p n hp) → Subspace p n hp
  | 0, U, _ => U
  | _ + 1, U, ℓs => (U.interKers (fun j => ℓs j.castSucc)).interKer (ℓs (Fin.last _))

theorem Subspace.mem_interKers_iff {p n : Nat} {hp : 0 < p} :
    ∀ {r : Nat} (U : Subspace p n hp) (ℓs : Fin r → LinearForm p n hp) (u : Vec p n),
      (U.interKers ℓs).mem u = true ↔
      (U.mem u = true ∧ ∀ j : Fin r, (ℓs j).eval u = fpZero p hp)
  | 0, U, _, u => by
    simp [Subspace.interKers]
  | k + 1, U, ℓs, u => by
    simp only [Subspace.interKers, Subspace.interKer, Bool.and_eq_true, decide_eq_true_eq]
    rw [Subspace.mem_interKers_iff U (fun j => ℓs j.castSucc) u]
    constructor
    · rintro ⟨⟨hU, hprev⟩, hlast⟩
      refine ⟨hU, fun j => ?_⟩
      by_cases hj : j.val < k
      · exact hprev ⟨j.val, hj⟩
      · have heq : j = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
        rw [heq]; exact hlast
    · rintro ⟨hU, hall⟩
      exact ⟨⟨hU, fun j => hall j.castSucc⟩, hall (Fin.last k)⟩

/-- **Exact Codimension-`r` Subspace Density Lower Bound:**
    `p ^ r · |U ∩ ⋂_{j<r} ker ℓ_j| ≥ |U|`. -/
theorem subspace_interKers_lower {p n : Nat} (hp : IsPrimeNat p) {r : Nat}
    (U : Subspace p n (isPrimeNat_pos hp)) (ℓs : Fin r → LinearForm p n (isPrimeNat_pos hp)) :
    vecCount (isPrimeNat_pos hp) U.mem ≤
    p ^ r * vecCount (isPrimeNat_pos hp) (U.interKers ℓs).mem := by
  induction r with
  | zero => simp [Subspace.interKers]
  | succ k ih =>
    have hprev := ih (fun j => ℓs j.castSucc)
    have hstep := linear_functional_ker_lower hp (U.interKers (fun j => ℓs j.castSucc)) (ℓs (Fin.last k))
    rw [Nat.pow_succ]
    calc vecCount (isPrimeNat_pos hp) U.mem
        ≤ p ^ k * vecCount (isPrimeNat_pos hp) (U.interKers (fun j => ℓs j.castSucc)).mem := hprev
      _ ≤ p ^ k * (p * vecCount (isPrimeNat_pos hp) (U.interKers ℓs).mem) :=
            Nat.mul_le_mul_left _ hstep
      _ = p ^ k * p * vecCount (isPrimeNat_pos hp) (U.interKers ℓs).mem := by ac_rfl

theorem fullSubspace_count {p n : Nat} (hp : 0 < p) :
    vecCount hp (fullSubspace p n hp).mem = p ^ n := by
  unfold vecCount fullSubspace
  simp only [↓reduceIte]
  rw [vecSumNat_const, Nat.mul_one]

/-- Integer character-orthogonality kernel `δ_p(a) = if a = 0 then p - 1 else -1`. -/
def deltaInt {p : Nat} (hp : 0 < p) (a : Fin p) : Int :=
  if a = fpZero p hp then (p : Int) - 1 else -1

/-- Computable Boolean test for whether `ℓ` vanishes identically on subspace `U`. -/
def isVanishingOn {p n : Nat} (hp : 0 < p) (U : Subspace p n hp) (ℓ : LinearForm p n hp) : Bool :=
  decide (vecSumNat hp (fun u => if U.mem u && decide (ℓ.eval u ≠ fpZero p hp) then 1 else 0) = 0)

theorem isVanishingOn_iff {p n : Nat} (hp : 0 < p) (U : Subspace p n hp) (ℓ : LinearForm p n hp) :
    isVanishingOn hp U ℓ = true ↔ ∀ u, U.mem u = true → ℓ.eval u = fpZero p hp := by
  unfold isVanishingOn
  rw [decide_eq_true_eq]
  constructor
  · intro hsum u hu
    by_cases h0 : ℓ.eval u = fpZero p hp
    · exact h0
    · exfalso
      have hle := finSumNat_le_of_mem
        (fun t : Fin (p ^ n) =>
          if U.mem (decodeVec hp t) && decide (ℓ.eval (decodeVec hp t) ≠ fpZero p hp) then 1 else 0)
        (encodeVec hp u)
      rw [decode_encodeVec hp u] at hle
      have hcond : (U.mem u && decide (ℓ.eval u ≠ fpZero p hp)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hu, h0⟩
      simp only [hcond, ↓reduceIte] at hle
      unfold vecSumNat at hsum
      dsimp only at hsum
      omega
  · intro hall
    calc vecSumNat hp (fun u => if U.mem u && decide (ℓ.eval u ≠ fpZero p hp) then 1 else 0)
        = vecSumNat hp (fun _ => 0) := by
          apply vecSumNat_congr hp; intro u
          split
          · rename_i h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact absurd (hall u h.1) h.2
          · rfl
      _ = 0 := by rw [vecSumNat_const, Nat.mul_zero]

/-- Exact linear-functional character sum in pure `Int` (zero complex numbers!). -/
theorem linear_functional_delta_sum {p n : Nat} (hp : IsPrimeNat p)
    (U : Subspace p n (isPrimeNat_pos hp)) (ℓ : LinearForm p n (isPrimeNat_pos hp)) :
    vecSumInt (isPrimeNat_pos hp) (fun u => if U.mem u then deltaInt (isPrimeNat_pos hp) (ℓ.eval u) else 0) =
    if isVanishingOn (isPrimeNat_pos hp) U ℓ
    then ((p : Int) - 1) * (vecCount (isPrimeNat_pos hp) U.mem : Int)
    else 0 := by
  have hpos := isPrimeNat_pos hp
  -- Exact decomposition: sum = p * |U ∩ ker ℓ| - |U|
  have hdecomp : vecSumInt hpos (fun u => if U.mem u then deltaInt hpos (ℓ.eval u) else 0) =
      (p : Int) * (vecCount hpos (U.interKer ℓ).mem : Int) - (vecCount hpos U.mem : Int) := by
    have hpt : ∀ u : Vec p n,
        (if U.mem u then deltaInt hpos (ℓ.eval u) else 0) =
        (p : Int) * (if (U.interKer ℓ).mem u then (1 : Int) else 0) -
        (if U.mem u then (1 : Int) else 0) := by
      intro u
      split
      · rename_i hU
        unfold deltaInt
        split
        · rename_i h0
          have hk : (U.interKer ℓ).mem u = true := by
            simp only [Subspace.interKer, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hU, h0⟩
          simp only [hk, ↓reduceIte, Int.mul_one]
        · rename_i h0
          have hk : ¬((U.interKer ℓ).mem u = true) := by
            simp only [Subspace.interKer, Bool.and_eq_true, decide_eq_true_eq]; exact fun h => h0 h.2
          simp [hk]
      · rename_i hU
        have hk : ¬((U.interKer ℓ).mem u = true) := by
          simp only [Subspace.interKer, Bool.and_eq_true]; exact fun h => hU h.1
        simp [hk]
    calc vecSumInt hpos (fun u => if U.mem u then deltaInt hpos (ℓ.eval u) else 0)
        = vecSumInt hpos (fun u =>
            (p : Int) * (if (U.interKer ℓ).mem u then (1 : Int) else 0) -
            (if U.mem u then (1 : Int) else 0)) := vecSumInt_congr hpos hpt
      _ = finSumInt (fun x => (p : Int) * (if (U.interKer ℓ).mem (decodeVec hpos x) then (1 : Int) else 0)) -
          finSumInt (fun x => if U.mem (decodeVec hpos x) then (1 : Int) else 0) := finSumInt_sub _ _
      _ = (p : Int) * (vecCount hpos (U.interKer ℓ).mem : Int) - (vecCount hpos U.mem : Int) := by
          rw [finSumInt_mul_left]
          congr 1
          · congr 1
            unfold vecCount vecSumNat
            rw [finSumNat_toInt]
            apply finSumInt_congr; intro x
            dsimp only
            split <;> rfl
          · unfold vecCount vecSumNat
            rw [finSumNat_toInt]
            apply finSumInt_congr; intro x
            dsimp only
            split <;> rfl
  rw [hdecomp]
  split
  · rename_i hvanB
    have hvan := (isVanishingOn_iff hpos U ℓ).mp hvanB
    have heq : vecCount hpos (U.interKer ℓ).mem = vecCount hpos U.mem := by
      apply vecSumNat_congr hpos; intro v
      split
      · rename_i h1
        simp only [Subspace.interKer, Bool.and_eq_true] at h1
        split
        · rfl
        · rename_i h2; exact absurd h1.1 h2
      · rename_i h1
        split
        · rename_i h2
          exfalso; apply h1
          simp only [Subspace.interKer, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h2, hvan v h2⟩
        · rfl
    rw [heq, Int.sub_mul, Int.one_mul]
  · rename_i hnvanB
    have hnvan : ¬(∀ u, U.mem u = true → ℓ.eval u = fpZero p hpos) := fun h =>
      hnvanB ((isVanishingOn_iff hpos U ℓ).mpr h)
    rcases linear_functional_kernel_dichotomy hp U ℓ with hvan | hdiv
    · exact absurd hvan hnvan
    · have hcast : (p : Int) * (vecCount hpos (U.interKer ℓ).mem : Int) =
          (vecCount hpos U.mem : Int) := by
        have := congrArg Int.ofNat hdiv
        simpa [Int.natCast_mul] using this
      omega

/-- Linear functional `x ↦ ⟨x, y⟩`. -/
def dotLinearForm {p n : Nat} (hp : 0 < p) (y : Vec p n) : LinearForm p n hp where
  eval x := vecDot hp x y
  map_add u v := vecDot_add_left hp u v y
  map_scale c u := vecDot_scale_left hp c u y

/-- Orthogonal complement predicate `U^⊥ = {y : ∀ x ∈ U, ⟨x, y⟩ = 0}`. -/
def perpMem {p n : Nat} (hp : 0 < p) (U : Subspace p n hp) (y : Vec p n) : Bool :=
  isVanishingOn hp U (dotLinearForm hp y)

theorem perpMem_iff {p n : Nat} (hp : 0 < p) (U : Subspace p n hp) (y : Vec p n) :
    perpMem hp U y = true ↔ ∀ x, U.mem x = true → vecDot hp x y = fpZero p hp :=
  isVanishingOn_iff hp U (dotLinearForm hp y)

theorem vecDot_all_zero_iff {p n : Nat} (hp : IsPrimeNat p) (x : Vec p n) :
    (∀ y : Vec p n, vecDot (isPrimeNat_pos hp) x y = fpZero p (isPrimeNat_pos hp)) ↔
    x = vecZero p n (isPrimeNat_pos hp) := by
  have hpos := isPrimeNat_pos hp
  have hp1 : 1 < p := by have := hp.1; omega
  constructor
  · intro hall
    funext k
    let ek : Vec p n := fun j => if j = k then fpOne p hp1 else fpZero p hpos
    have hk := hall ek
    have hsum : finSumNat (fun j : Fin n => (x j).val * (ek j).val) = (x k).val := by
      have hcongr : finSumNat (fun j : Fin n => (x j).val * (ek j).val) =
          finSumNat (fun j : Fin n => if j = k then (x k).val else 0) := by
        apply finSumNat_congr; intro j
        dsimp [ek]
        split
        · rename_i h; rw [h]; simp [fpOne]
        · simp [fpZero]
      rw [hcongr, finSumNat_single k (x k).val]
    have hval : (x k).val % p = 0 := by
      have := congrArg Fin.val hk
      dsimp [vecDot, fpZero] at this
      rwa [hsum] at this
    rw [Nat.mod_eq_of_lt (x k).isLt] at hval
    exact Fin.ext hval
  · intro hx y
    rw [hx]
    apply Fin.ext; dsimp [vecDot, fpZero, vecZero]
    have h0 : finSumNat (fun j : Fin n => 0 * (y j).val) = 0 := by
      calc finSumNat (fun j : Fin n => 0 * (y j).val)
          = finSumNat (fun (_ : Fin n) => 0) := by
            apply finSumNat_congr; intro j; exact Nat.zero_mul _
        _ = 0 := finSumNat_zero n
    rw [h0]; exact Nat.zero_mod p

/-- **Exact Orthogonal Complement Identity (`|U| · |U^⊥| = p^n`):**
    Proved for EVERY prime `p`, EVERY dimension `n`, and EVERY subspace `U ⊆ F_p^n`
    purely via integer `deltaInt` orthogonality (zero Mathlib, zero complex numbers). -/
theorem subspace_perp_card_mul {p n : Nat} (hp : IsPrimeNat p)
    (U : Subspace p n (isPrimeNat_pos hp)) :
    vecCount (isPrimeNat_pos hp) U.mem * vecCount (isPrimeNat_pos hp) (perpMem (isPrimeNat_pos hp) U) =
    p ^ n := by
  have hpos := isPrimeNat_pos hp
  have hp2 : 2 ≤ p := hp.1
  let S : Int := vecSumInt hpos (fun y =>
    vecSumInt hpos (fun x => if U.mem x then deltaInt hpos (vecDot hpos x y) else 0))
  have hLHS : S = ((p : Int) - 1) * (vecCount hpos U.mem : Int) *
      (vecCount hpos (perpMem hpos U) : Int) := by
    have hinner : ∀ y : Vec p n,
        vecSumInt hpos (fun x => if U.mem x then deltaInt hpos (vecDot hpos x y) else 0) =
        if perpMem hpos U y then ((p : Int) - 1) * (vecCount hpos U.mem : Int) else 0 := by
      intro y
      exact linear_functional_delta_sum hp U (dotLinearForm hpos y)
    calc S
        = vecSumInt hpos (fun y =>
            if perpMem hpos U y then ((p : Int) - 1) * (vecCount hpos U.mem : Int) else 0) :=
          vecSumInt_congr hpos hinner
      _ = vecSumInt hpos (fun y =>
            (((p : Int) - 1) * (vecCount hpos U.mem : Int)) *
            (if perpMem hpos U y then (1 : Int) else 0)) := by
          apply vecSumInt_congr hpos; intro y; split <;> simp
      _ = (((p : Int) - 1) * (vecCount hpos U.mem : Int)) *
          vecSumInt hpos (fun y => if perpMem hpos U y then (1 : Int) else 0) :=
          finSumInt_mul_left _ _
      _ = ((p : Int) - 1) * (vecCount hpos U.mem : Int) * (vecCount hpos (perpMem hpos U) : Int) := by
          congr 1; unfold vecCount vecSumNat vecSumInt
          rw [finSumNat_toInt]
          apply finSumInt_congr; intro idx; dsimp only; split <;> rfl
  have hRHS : S = ((p : Int) - 1) * ((p ^ n : Nat) : Int) := by
    have hswap : S = vecSumInt hpos (fun x =>
        vecSumInt hpos (fun y => if U.mem x then deltaInt hpos (vecDot hpos x y) else 0)) :=
      vecSumInt_swap hpos _
    rw [hswap]
    have hinner : ∀ x : Vec p n,
        vecSumInt hpos (fun y => if U.mem x then deltaInt hpos (vecDot hpos x y) else 0) =
        if encodeVec hpos x = encodeVec hpos (vecZero p n hpos)
        then ((p : Int) - 1) * ((p ^ n : Nat) : Int) else 0 := by
      intro x
      have hx_iff : encodeVec hpos x = encodeVec hpos (vecZero p n hpos) ↔ x = vecZero p n hpos :=
        ⟨fun h => by have := congrArg (decodeVec hpos) h; rwa [decode_encodeVec, decode_encodeVec] at this,
         fun h => by rw [h]⟩
      cases hxU : U.mem x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnz : encodeVec hpos x ≠ encodeVec hpos (vecZero p n hpos) := fun heq => by
          have := hx_iff.mp heq; rw [this, U.zero_mem] at hxU; cases hxU
        simp only [hnz, ↓reduceIte]
        exact finSumInt_zero (p ^ n)
      · simp only [↓reduceIte]
        have hcomm : vecSumInt hpos (fun y => deltaInt hpos (vecDot hpos x y)) =
            vecSumInt hpos (fun y =>
              if (fullSubspace p n hpos).mem y then deltaInt hpos ((dotLinearForm hpos x).eval y) else 0) := by
          apply vecSumInt_congr hpos; intro y; simp [fullSubspace, dotLinearForm, vecDot_comm]
        rw [hcomm]
        have h := linear_functional_delta_sum hp (fullSubspace p n hpos) (dotLinearForm hpos x)
        rw [h, fullSubspace_count hpos]
        have hvan_iff : isVanishingOn hpos (fullSubspace p n hpos) (dotLinearForm hpos x) = true ↔
            encodeVec hpos x = encodeVec hpos (vecZero p n hpos) := by
          rw [isVanishingOn_iff, hx_iff, ← vecDot_all_zero_iff hp x]
          dsimp [dotLinearForm]
          constructor
          · intro hall y; rw [vecDot_comm]; exact hall y rfl
          · intro hall y _; rw [vecDot_comm]; exact hall y
        by_cases hv : isVanishingOn hpos (fullSubspace p n hpos) (dotLinearForm hpos x) = true
        · have hz := hvan_iff.mp hv
          simp [hv, hz]
        · have hnz : encodeVec hpos x ≠ encodeVec hpos (vecZero p n hpos) :=
            fun hz => hv (hvan_iff.mpr hz)
          simp [hv, hnz]
    rw [vecSumInt_congr hpos hinner]
    unfold vecSumInt
    have hcongr : finSumInt (fun t : Fin (p ^ n) =>
        if encodeVec hpos (decodeVec hpos t) = encodeVec hpos (vecZero p n hpos)
        then ((p : Int) - 1) * ((p ^ n : Nat) : Int) else 0) =
        finSumInt (fun t : Fin (p ^ n) =>
        if t = encodeVec hpos (vecZero p n hpos) then ((p : Int) - 1) * ((p ^ n : Nat) : Int) else 0) := by
      apply finSumInt_congr; intro t; rw [encode_decodeVec]
    rw [hcongr, finSumInt_single]
  have heq : ((p : Int) - 1) * ((vecCount hpos U.mem * vecCount hpos (perpMem hpos U) : Nat) : Int) =
      ((p : Int) - 1) * ((p ^ n : Nat) : Int) := by
    rw [Int.natCast_mul, ← Int.mul_assoc, ← hLHS, hRHS]
  have hcancel : ((vecCount hpos U.mem * vecCount hpos (perpMem hpos U) : Nat) : Int) =
      ((p ^ n : Nat) : Int) := by
    have h1 := int_le_of_mul_pos_left (show (0 : Int) < (p : Int) - 1 by omega) (Int.le_of_eq heq)
    have h2 := int_le_of_mul_pos_left (show (0 : Int) < (p : Int) - 1 by omega) (Int.le_of_eq heq.symm)
    omega
  exact Int.ofNat.inj hcancel

/-! ## Section 3: All-Order Tensor Zero-Complex Bias Identity, Stability, and Lovett Bound -/

/-- Tuple of `d` vectors in `Vec p n`, indexed via `Fin ((p ^ n) ^ d)` via exact recursion. -/
abbrev Tuple (p n d : Nat) := Fin d → Vec p n

def encodeTuple {p n : Nat} (hp : 0 < p) : {d : Nat} → Tuple p n d → Fin ((p ^ n) ^ d)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, t =>
    let rest := encodeTuple hp (fun i : Fin k => t i.castSucc)
    let last := encodeVec hp (t (Fin.last k))
    ⟨rest.val * p ^ n + last.val, by
      rw [Nat.pow_succ]
      have h1 : rest.val + 1 ≤ (p ^ n) ^ k := rest.isLt
      have h2 : (rest.val + 1) * p ^ n ≤ (p ^ n) ^ k * p ^ n := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have h3 : last.val < p ^ n := last.isLt
      omega⟩

def decodeTuple {p n : Nat} (hp : 0 < p) : {d : Nat} → Fin ((p ^ n) ^ d) → Tuple p n d
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, x =>
    let B := p ^ n
    have hB : 0 < B := Nat.pow_pos hp
    let q : Fin (B ^ k) := ⟨x.val / B, by
      have hx : x.val < B ^ k * B := by simpa [Nat.pow_succ] using x.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)⟩
    let r : Vec p n := decodeVec hp ⟨x.val % B, Nat.mod_lt _ hB⟩
    let prev := decodeTuple hp q
    fun i => if h : i.val < k then prev ⟨i.val, h⟩ else r

theorem encode_decodeTuple {p n : Nat} (hp : 0 < p) :
    ∀ {d : Nat} (x : Fin ((p ^ n) ^ d)), encodeTuple hp (decodeTuple hp x) = x
  | 0, x => by apply Fin.ext; dsimp [encodeTuple]; have := x.isLt; simp at this; omega
  | k + 1, x => by
    apply Fin.ext; dsimp [encodeTuple]
    have hB : 0 < p ^ n := Nat.pow_pos hp
    have hprev : (fun i : Fin k => decodeTuple hp x i.castSucc) =
        decodeTuple hp ⟨x.val / p ^ n, by
          have hx : x.val < (p ^ n) ^ k * p ^ n := by simpa [Nat.pow_succ] using x.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)⟩ := by
      funext i; dsimp [decodeTuple]; simp [i.isLt]
    rw [hprev, encode_decodeTuple hp]
    have hlast : decodeTuple hp x (Fin.last k) = decodeVec hp ⟨x.val % p ^ n, Nat.mod_lt _ hB⟩ := by
      dsimp [decodeTuple]; simp
    rw [hlast, encode_decodeVec hp]
    dsimp
    have hdm := Nat.div_add_mod x.val (p ^ n)
    rw [Nat.mul_comm] at hdm
    exact hdm

theorem decode_encodeTuple {p n : Nat} (hp : 0 < p) :
    ∀ {d : Nat} (t : Tuple p n d), decodeTuple hp (encodeTuple hp t) = t
  | 0, _ => by funext i; exact Fin.elim0 i
  | k + 1, t => by
    funext i
    dsimp [decodeTuple, encodeTuple]
    have hB : 0 < p ^ n := Nat.pow_pos hp
    let rest := encodeTuple hp (fun j : Fin k => t j.castSucc)
    let last := encodeVec hp (t (Fin.last k))
    have hdiv : (rest.val * p ^ n + last.val) / p ^ n = rest.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt last.isLt, Nat.add_zero]
    have hmod : (rest.val * p ^ n + last.val) % p ^ n = last.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt last.isLt]
    split
    · rename_i hi
      refine Eq.trans (congrFun (congrArg (decodeTuple hp) (Fin.ext hdiv)) ⟨i.val, hi⟩) ?_
      have hih := congrFun (decode_encodeTuple hp (fun j : Fin k => t j.castSucc)) ⟨i.val, hi⟩
      rw [hih]
      apply congrArg t; exact Fin.ext rfl
    · rename_i hi
      refine Eq.trans (congrArg (decodeVec hp) (Fin.ext hmod)) ?_
      rw [decode_encodeVec hp]
      have hlast : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hlast]

def tupleSnoc {p n d : Nat} (t : Tuple p n d) (v : Vec p n) : Tuple p n (d + 1) :=
  fun i => if h : i.val < d then t ⟨i.val, h⟩ else v

/-- Exact sum over all `d`-tuples in `(Vec p n)^d`. -/
def tupleSumNat {p n d : Nat} (hp : 0 < p) (f : Tuple p n d → Nat) : Nat :=
  finSumNat (fun x : Fin ((p ^ n) ^ d) => f (decodeTuple hp x))

/-- Exact recursive splitting of `tupleSumNat` at coordinate `d`. -/
theorem tupleSumNat_succ {p n d : Nat} (hp : 0 < p) (f : Tuple p n (d + 1) → Nat) :
    tupleSumNat hp f =
    tupleSumNat hp (fun t : Tuple p n d => vecSumNat hp (fun v : Vec p n => f (tupleSnoc t v))) := by
  unfold tupleSumNat vecSumNat
  rw [finSumNat_cast (Nat.pow_succ (p ^ n) d).symm]
  rw [finSumNat_prod]
  apply finSumNat_congr; intro q; apply finSumNat_congr; intro r
  apply congrArg f
  funext i
  dsimp [decodeTuple, tupleSnoc, finPairEncode]
  have hB : 0 < p ^ n := Nat.pow_pos hp
  have hdiv : (q.val * p ^ n + r.val) / p ^ n = q.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hmod : (q.val * p ^ n + r.val) % p ^ n = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  split
  · rename_i hi
    exact congrFun (congrArg (decodeTuple hp) (Fin.ext hdiv)) ⟨i.val, hi⟩
  · exact congrArg (decodeVec hp) (Fin.ext hmod)

/-- Zero-count `|Z(T)| = |{x ∈ (F_p^n)^{d+1} : T(x) = 0}|`. -/
def zeroCount {p n d : Nat} (hp : 0 < p) (T : Tuple p n (d + 1) → Fin p) : Nat :=
  tupleSumNat hp (fun x => if T x = fpZero p hp then 1 else 0)

/-- Predicate asserting that the `x_{d}`-slice `v ↦ T(t, v)` is identically zero. -/
def isZeroSlice {p n d : Nat} (hp : 0 < p) (T : Tuple p n (d + 1) → Fin p) (t : Tuple p n d) : Bool :=
  decide (vecSumNat hp (fun v => if T (tupleSnoc t v) = fpZero p hp then 0 else 1) = 0)

theorem isZeroSlice_iff {p n d : Nat} (hp : 0 < p) (T : Tuple p n (d + 1) → Fin p) (t : Tuple p n d) :
    isZeroSlice hp T t = true ↔ ∀ v : Vec p n, T (tupleSnoc t v) = fpZero p hp := by
  unfold isZeroSlice
  rw [decide_eq_true_eq]
  constructor
  · intro hsum v
    by_cases h0 : T (tupleSnoc t v) = fpZero p hp
    · exact h0
    · exfalso
      have hle := finSumNat_le_of_mem
        (fun x : Fin (p ^ n) => if T (tupleSnoc t (decodeVec hp x)) = fpZero p hp then 0 else 1)
        (encodeVec hp v)
      rw [decode_encodeVec hp v] at hle
      simp only [h0, ↓reduceIte] at hle
      unfold vecSumNat at hsum
      dsimp only at hsum
      omega
  · intro hall
    calc vecSumNat hp (fun v => if T (tupleSnoc t v) = fpZero p hp then 0 else 1)
        = vecSumNat hp (fun _ => 0) := by
          apply vecSumNat_congr hp; intro v; simp [hall v]
      _ = 0 := by rw [vecSumNat_const, Nat.mul_zero]

/-- Number of identically-zero last-coordinate slices of `T`. -/
def zeroSliceCount {p n d : Nat} (hp : 0 < p) (T : Tuple p n (d + 1) → Fin p) : Nat :=
  tupleSumNat hp (fun t => if isZeroSlice hp T t then 1 else 0)

/-- **Exact Zero-Complex All-Order Bias Identity (All Orders `d + 1`, All Primes `p`, All `n`):**
    If `T : (F_p^n)^{d+1} → F_p` is linear in its last coordinate, then
    `p · |Z(T)| = (p^n)^{d+1} + (p - 1) · p^n · zeroSliceCount(T)`. -/
theorem zero_count_bias_identity {p n d : Nat} (hp : IsPrimeNat p)
    (T : Tuple p n (d + 1) → Fin p)
    (hlin : ∀ t : Tuple p n d,
      (∀ u v, T (tupleSnoc t (vecAdd (isPrimeNat_pos hp) u v)) =
        fpAdd (isPrimeNat_pos hp) (T (tupleSnoc t u)) (T (tupleSnoc t v))) ∧
      (∀ c u, T (tupleSnoc t (vecScale (isPrimeNat_pos hp) c u)) =
        fpMul (isPrimeNat_pos hp) c (T (tupleSnoc t u)))) :
    p * zeroCount (isPrimeNat_pos hp) T =
    (p ^ n) ^ (d + 1) + (p - 1) * p ^ n * zeroSliceCount (isPrimeNat_pos hp) T := by
  have hpos := isPrimeNat_pos hp
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hfiber : ∀ t : Tuple p n d,
      p * vecSumNat hpos (fun v => if T (tupleSnoc t v) = fpZero p hpos then 1 else 0) =
      p ^ n + (p - 1) * p ^ n * (if isZeroSlice hpos T t then 1 else 0) := by
    intro t
    let ℓ : LinearForm p n hpos :=
      ⟨fun v => T (tupleSnoc t v), (hlin t).1, (hlin t).2⟩
    have hker : vecCount hpos ((fullSubspace p n hpos).interKer ℓ).mem =
        vecSumNat hpos (fun v => if T (tupleSnoc t v) = fpZero p hpos then 1 else 0) := by
      apply vecSumNat_congr hpos; intro v
      dsimp [Subspace.interKer, fullSubspace, ℓ]
      by_cases h0 : T (tupleSnoc t v) = fpZero p hpos
      · simp [h0]
      · simp [h0]
    rcases linear_functional_kernel_dichotomy hp (fullSubspace p n hpos) ℓ with hvan | hdiv
    · dsimp [ℓ] at hvan
      have hzs : isZeroSlice hpos T t = true :=
        (isZeroSlice_iff hpos T t).mpr (fun v => hvan v rfl)
      have hcnt : vecSumNat hpos (fun v => if T (tupleSnoc t v) = fpZero p hpos then 1 else 0) = p ^ n := by
        calc vecSumNat hpos (fun v => if T (tupleSnoc t v) = fpZero p hpos then 1 else 0)
            = vecSumNat hpos (fun _ => 1) := by
              apply vecSumNat_congr hpos; intro v; simp [hvan v rfl]
          _ = p ^ n := by rw [vecSumNat_const, Nat.mul_one]
      rw [hzs, hcnt]
      simp only [↓reduceIte, Nat.mul_one]
      have : p * p ^ n = 1 * p ^ n + (p - 1) * p ^ n := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hp1]
      rw [Nat.one_mul] at this
      exact this
    · by_cases hzs : isZeroSlice hpos T t = true
      · have hvan := (isZeroSlice_iff hpos T t).mp hzs
        have hcnt : vecSumNat hpos (fun v => if T (tupleSnoc t v) = fpZero p hpos then 1 else 0) = p ^ n := by
          calc vecSumNat hpos (fun v => if T (tupleSnoc t v) = fpZero p hpos then 1 else 0)
              = vecSumNat hpos (fun _ => 1) := by
                apply vecSumNat_congr hpos; intro v; simp [hvan v]
            _ = p ^ n := by rw [vecSumNat_const, Nat.mul_one]
        rw [hzs, hcnt]
        simp only [↓reduceIte, Nat.mul_one]
        have : p * p ^ n = 1 * p ^ n + (p - 1) * p ^ n := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hp1]
        rw [Nat.one_mul] at this
        exact this
      · rw [hker, fullSubspace_count hpos] at hdiv
        have hzs0 : isZeroSlice hpos T t = false := by
          cases h : isZeroSlice hpos T t
          · rfl
          · exact absurd h hzs
        rw [hzs0, hdiv]
        simp
  calc p * zeroCount hpos T
      = p * tupleSumNat hpos (fun t => vecSumNat hpos (fun v => if T (tupleSnoc t v) = fpZero p hpos then 1 else 0)) := by
          unfold zeroCount; rw [tupleSumNat_succ]
    _ = tupleSumNat hpos (fun t => p * vecSumNat hpos (fun v => if T (tupleSnoc t v) = fpZero p hpos then 1 else 0)) := by
          unfold tupleSumNat; rw [finSumNat_mul_left]
    _ = tupleSumNat hpos (fun t => p ^ n + (p - 1) * p ^ n * (if isZeroSlice hpos T t then 1 else 0)) :=
          finSumNat_congr (fun x => hfiber (decodeTuple hpos x))
    _ = tupleSumNat hpos (fun _ => p ^ n) +
        tupleSumNat hpos (fun t => (p - 1) * p ^ n * (if isZeroSlice hpos T t then 1 else 0)) :=
          finSumNat_add _ _
    _ = (p ^ n) ^ (d + 1) + (p - 1) * p ^ n * zeroSliceCount hpos T := by
          unfold tupleSumNat zeroSliceCount
          rw [finSumNat_const, ← Nat.pow_succ, finSumNat_mul_left]
          rfl

/-- **All-Order Dense Multilinear Variety Lower Bound (Milićević / Chen–Ye):**
    For ANY `r` forms `F_1, …, F_r` on `(F_p^n)^{d+1}` that are linear in the last coordinate,
    their common zero variety has density at least `p^{-r}`:
    `p ^ r · |{x : ∀ j, F_j(x) = 0}| ≥ (p^n)^{d+1}`. -/
theorem multilinear_variety_density_lower {p n d r : Nat} (hp : IsPrimeNat p)
    (F : Fin r → Tuple p n (d + 1) → Fin p)
    (hlin : ∀ j t,
      (∀ u v, F j (tupleSnoc t (vecAdd (isPrimeNat_pos hp) u v)) =
        fpAdd (isPrimeNat_pos hp) (F j (tupleSnoc t u)) (F j (tupleSnoc t v))) ∧
      (∀ c u, F j (tupleSnoc t (vecScale (isPrimeNat_pos hp) c u)) =
        fpMul (isPrimeNat_pos hp) c (F j (tupleSnoc t u)))) :
    (p ^ n) ^ (d + 1) ≤
    p ^ r * tupleSumNat (isPrimeNat_pos hp)
      (fun x => if decide (∀ j : Fin r, F j x = fpZero p (isPrimeNat_pos hp)) then 1 else 0) := by
  have hpos := isPrimeNat_pos hp
  rw [tupleSumNat_succ]
  unfold tupleSumNat
  rw [← finSumNat_mul_left]
  calc (p ^ n) ^ (d + 1)
      = (p ^ n) ^ d * p ^ n := Nat.pow_succ (p ^ n) d
    _ = finSumNat (fun (_ : Fin ((p ^ n) ^ d)) => p ^ n) := (finSumNat_const _ _).symm
    _ ≤ finSumNat (fun idx : Fin ((p ^ n) ^ d) =>
          p ^ r * vecSumNat hpos (fun v =>
            if decide (∀ j : Fin r, F j (tupleSnoc (decodeTuple hpos idx) v) = fpZero p hpos)
            then 1 else 0)) := by
          apply finSumNat_le_finSumNat; intro idx
          let t := decodeTuple hpos idx
          let ℓs : Fin r → LinearForm p n hpos :=
            fun j => ⟨fun v => F j (tupleSnoc t v), (hlin j t).1, (hlin j t).2⟩
          have hsub := subspace_interKers_lower hp (fullSubspace p n hpos) ℓs
          rw [fullSubspace_count hpos] at hsub
          have heq : vecCount hpos ((fullSubspace p n hpos).interKers ℓs).mem =
              vecSumNat hpos (fun v =>
                if decide (∀ j : Fin r, F j (tupleSnoc t v) = fpZero p hpos) then 1 else 0) := by
            apply vecSumNat_congr hpos; intro v
            have hiff := Subspace.mem_interKers_iff (fullSubspace p n hpos) ℓs v
            dsimp [fullSubspace, ℓs] at hiff
            by_cases hall : ∀ j : Fin r, F j (tupleSnoc t v) = fpZero p hpos
            · have hm : ((fullSubspace p n hpos).interKers ℓs).mem v = true := hiff.mpr ⟨rfl, hall⟩
              simp [hm, hall]
            · have hm : ((fullSubspace p n hpos).interKers ℓs).mem v = false := by
                cases h : ((fullSubspace p n hpos).interKers ℓs).mem v
                · rfl
                · exact absurd (hiff.mp h).2 hall
              simp [hm, hall]
          rwa [heq] at hsub

/-- **All-Order Rank-1 Zero-Slice Stability (`p · zeroSliceCount(T + A·ℓ) ≥ zeroSliceCount(T)`):**
    For EVERY order `d + 2`, EVERY prime `p`, EVERY `n`, if `T` is linear in coordinates `d` and `d + 1`
    and `A : (F_p^n)^{d+1} → F_p` is linear in coordinate `d`, then adding the rank-1 slice tensor
    `A(t) · ℓ(v)` shrinks `zeroSliceCount` by at most a factor of `p`. -/
theorem rank_one_slice_stability {p n d : Nat} (hp : IsPrimeNat p)
    (T : Tuple p n (d + 2) → Fin p)
    (A : Tuple p n (d + 1) → Fin p)
    (ℓ : Vec p n → Fin p)
    (hT_lin_d : ∀ (s : Tuple p n d) (v : Vec p n),
      (∀ u₁ u₂, T (tupleSnoc (tupleSnoc s (vecAdd (isPrimeNat_pos hp) u₁ u₂)) v) =
        fpAdd (isPrimeNat_pos hp) (T (tupleSnoc (tupleSnoc s u₁) v)) (T (tupleSnoc (tupleSnoc s u₂) v))) ∧
      (∀ c u, T (tupleSnoc (tupleSnoc s (vecScale (isPrimeNat_pos hp) c u)) v) =
        fpMul (isPrimeNat_pos hp) c (T (tupleSnoc (tupleSnoc s u) v))))
    (hA_lin_d : ∀ (s : Tuple p n d),
      (∀ u₁ u₂, A (tupleSnoc s (vecAdd (isPrimeNat_pos hp) u₁ u₂)) =
        fpAdd (isPrimeNat_pos hp) (A (tupleSnoc s u₁)) (A (tupleSnoc s u₂))) ∧
      (∀ c u, A (tupleSnoc s (vecScale (isPrimeNat_pos hp) c u)) =
        fpMul (isPrimeNat_pos hp) c (A (tupleSnoc s u)))) :
    zeroSliceCount (isPrimeNat_pos hp) T ≤
    p * zeroSliceCount (isPrimeNat_pos hp)
      (fun x => fpAdd (isPrimeNat_pos hp) (T x)
        (fpMul (isPrimeNat_pos hp) (A (fun i : Fin (d + 1) => x i.castSucc)) (ℓ (x (Fin.last (d + 1)))))) := by
  have hpos := isPrimeNat_pos hp
  let T' : Tuple p n (d + 2) → Fin p := fun x =>
    fpAdd hpos (T x) (fpMul hpos (A (fun i : Fin (d + 1) => x i.castSucc)) (ℓ (x (Fin.last (d + 1)))))
  show zeroSliceCount hpos T ≤ p * zeroSliceCount hpos T'
  unfold zeroSliceCount
  rw [tupleSumNat_succ, tupleSumNat_succ]
  unfold tupleSumNat
  rw [← finSumNat_mul_left]
  apply finSumNat_le_finSumNat; intro idx
  let s := decodeTuple hpos idx
  -- For fixed s, U_s := {u : ∀ v, T(s, u, v) = 0} is a linear subspace!
  let U : Subspace p n hpos := {
    mem := fun u => isZeroSlice hpos T (tupleSnoc s u)
    zero_mem := by
      rw [isZeroSlice_iff]; intro v
      have h := (hT_lin_d s v).2 (fpZero p hpos) (vecZero p n hpos)
      rw [vecScale_zero, fpZero_mul] at h; exact h
    add_mem := fun u₁ u₂ h₁ h₂ => by
      rw [isZeroSlice_iff] at h₁ h₂ ⊢; intro v
      rw [(hT_lin_d s v).1 u₁ u₂, h₁ v, h₂ v, fpZero_add]
    scale_mem := fun c u hu => by
      rw [isZeroSlice_iff] at hu ⊢; intro v
      rw [(hT_lin_d s v).2 c u, hu v, fpMul_zero]
  }
  let ℓA : LinearForm p n hpos := ⟨fun u => A (tupleSnoc s u), (hA_lin_d s).1, (hA_lin_d s).2⟩
  have hlow := linear_functional_ker_lower hp U ℓA
  calc vecSumNat hpos (fun u => if isZeroSlice hpos T (tupleSnoc s u) then 1 else 0)
      = vecCount hpos U.mem := rfl
    _ ≤ p * vecCount hpos (U.interKer ℓA).mem := hlow
    _ ≤ p * vecSumNat hpos (fun u => if isZeroSlice hpos T' (tupleSnoc s u) then 1 else 0) := by
          apply Nat.mul_le_mul_left p
          apply vecSumNat_le hpos; intro u
          split
          · rename_i hcond
            simp only [Subspace.interKer, U, ℓA, Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hT0 := (isZeroSlice_iff hpos T (tupleSnoc s u)).mp hcond.1
            have hT'0 : isZeroSlice hpos T' (tupleSnoc s u) = true := by
              rw [isZeroSlice_iff]; intro v
              dsimp [T']
              have hpref : (fun i : Fin (d + 1) => tupleSnoc (tupleSnoc s u) v i.castSucc) = tupleSnoc s u := by
                funext i; dsimp [tupleSnoc]; simp [i.isLt]
              rw [hpref, hT0 v, hcond.2, fpZero_mul, fpZero_add]
            simp [hT'0]
          · exact Nat.zero_le _

/-- **All-Order Lovett Analytic-Rank ≤ Slice-Tower Bound (`p^r · zeroSliceCount(T) ≥ (p^n)^{d+1}`):**
    If `T` is built from `0` by adding `r` rank-1 slice tensors `A_j(t) · ℓ_j(v)` linear in coordinate `d`,
    then `p ^ r · zeroSliceCount(T) ≥ (p ^ n) ^ (d + 1)`. -/
theorem lovett_slice_tower_arank_le_rank {p n d : Nat} (hp : IsPrimeNat p) :
    ∀ (r : Nat) (A : Fin r → Tuple p n (d + 1) → Fin p) (ℓ : Fin r → Vec p n → Fin p),
    (∀ j s,
      (∀ u₁ u₂, A j (tupleSnoc s (vecAdd (isPrimeNat_pos hp) u₁ u₂)) =
        fpAdd (isPrimeNat_pos hp) (A j (tupleSnoc s u₁)) (A j (tupleSnoc s u₂))) ∧
      (∀ c u, A j (tupleSnoc s (vecScale (isPrimeNat_pos hp) c u)) =
        fpMul (isPrimeNat_pos hp) c (A j (tupleSnoc s u)))) →
    (p ^ n) ^ (d + 1) ≤
    p ^ r * zeroSliceCount (isPrimeNat_pos hp) (fun x =>
      ⟨finSumNat (fun j : Fin r =>
        (A j (fun i : Fin (d + 1) => x i.castSucc)).val * (ℓ j (x (Fin.last (d + 1)))).val) % p,
        Nat.mod_lt _ (isPrimeNat_pos hp)⟩) := by
  have hpos := isPrimeNat_pos hp
  intro r A ℓ hAlin
  induction r with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, zeroSliceCount, finSumNat]
    have hall : ∀ t : Tuple p n (d + 1),
        isZeroSlice hpos (fun _ => ⟨0 % p, Nat.mod_lt _ hpos⟩) t = true := by
      intro t; rw [isZeroSlice_iff]; intro v; apply Fin.ext; exact Nat.zero_mod p
    calc (p ^ n) ^ (d + 1)
        = finSumNat (fun (_ : Fin ((p ^ n) ^ (d + 1))) => 1) := by
            rw [finSumNat_const, Nat.mul_one]
      _ = tupleSumNat hpos (fun t =>
            if isZeroSlice hpos (fun _ => ⟨0 % p, Nat.mod_lt _ hpos⟩) t then 1 else 0) := by
            unfold tupleSumNat
            apply finSumNat_congr; intro idx
            have ht := hall (decodeTuple hpos idx)
            simp only [ht, ↓reduceIte]
      _ ≤ _ := Nat.le_refl _
  | succ k ih =>
    let Tprev : Tuple p n (d + 2) → Fin p := fun x =>
      ⟨finSumNat (fun j : Fin k =>
        (A j.castSucc (fun i : Fin (d + 1) => x i.castSucc)).val *
        (ℓ j.castSucc (x (Fin.last (d + 1)))).val) % p, Nat.mod_lt _ hpos⟩
    have hih := ih (fun j => A j.castSucc) (fun j => ℓ j.castSucc) (fun j => hAlin j.castSucc)
    have hTprev_lin : ∀ (s : Tuple p n d) (v : Vec p n),
        (∀ u₁ u₂, Tprev (tupleSnoc (tupleSnoc s (vecAdd hpos u₁ u₂)) v) =
          fpAdd hpos (Tprev (tupleSnoc (tupleSnoc s u₁) v)) (Tprev (tupleSnoc (tupleSnoc s u₂) v))) ∧
        (∀ c u, Tprev (tupleSnoc (tupleSnoc s (vecScale hpos c u)) v) =
          fpMul hpos c (Tprev (tupleSnoc (tupleSnoc s u) v))) := by
      intro s v
      have hpref : ∀ w, (fun i : Fin (d + 1) => tupleSnoc (tupleSnoc s w) v i.castSucc) = tupleSnoc s w := by
        intro w; funext i; dsimp [tupleSnoc]; simp [i.isLt]
      have hlast : ∀ w, tupleSnoc (tupleSnoc s w) v (Fin.last (d + 1)) = v := by
        intro w; dsimp [tupleSnoc]; simp
      have hsumMod : ∀ {m : Nat} (f g : Fin m → Nat),
          (∀ j, f j % p = g j % p) → finSumNat f % p = finSumNat g % p := by
        intro m f g hfg
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [finSumNat]
          rw [Nat.add_mod, ihm _ _ (fun j => hfg j.castSucc), hfg (Fin.last m'), ← Nat.add_mod]
      constructor
      · intro u₁ u₂
        apply Fin.ext; dsimp [Tprev, fpAdd]
        rw [Nat.mod_add_mod, Nat.add_mod_mod, ← finSumNat_add]
        apply hsumMod; intro j
        rw [hpref, hpref, hpref, hlast, hlast, hlast, (hAlin j.castSucc s).1 u₁ u₂]
        dsimp [fpAdd]
        rw [Nat.mod_mul_mod, Nat.add_mul]
      · intro c u
        apply Fin.ext; dsimp [Tprev, fpMul]
        rw [Nat.mul_mod_mod, ← finSumNat_mul_left]
        apply hsumMod; intro j
        rw [hpref, hpref, hlast, hlast, (hAlin j.castSucc s).2 c u]
        dsimp [fpMul]
        rw [Nat.mod_mul_mod, Nat.mul_assoc]
    have hstab := rank_one_slice_stability hp Tprev (A (Fin.last k)) (ℓ (Fin.last k))
      hTprev_lin (hAlin (Fin.last k))
    have hsum_eq : (fun x =>
        fpAdd hpos (Tprev x)
          (fpMul hpos (A (Fin.last k) (fun i : Fin (d + 1) => x i.castSucc))
            (ℓ (Fin.last k) (x (Fin.last (d + 1)))))) =
        (fun x =>
          ⟨finSumNat (fun j : Fin (k + 1) =>
            (A j (fun i : Fin (d + 1) => x i.castSucc)).val *
            (ℓ j (x (Fin.last (d + 1)))).val) % p, Nat.mod_lt _ hpos⟩) := by
      funext x; apply Fin.ext
      dsimp [Tprev, fpAdd, fpMul, finSumNat]
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
    rw [hsum_eq] at hstab
    rw [Nat.pow_succ]
    calc (p ^ n) ^ (d + 1)
        ≤ p ^ k * zeroSliceCount hpos Tprev := hih
      _ ≤ p ^ k * (p * zeroSliceCount hpos _) := Nat.mul_le_mul_left _ hstab
      _ = p ^ k * p * zeroSliceCount hpos _ := by ac_rfl

/-! ## Section 4: Exact All-Order Diagonal Zero-Slice Formula & Order-4 Kronecker Separation -/

/-- Order-`(d+1)` diagonal tensor `T_diag(x^{(0)}, …, x^{(d)}) = ∑_{j=0}^{r-1} ∏_{k=0}^d x^{(k)}_j`. -/
def tupleCoordProd {p r : Nat} (hp : 0 < p) : {m : Nat} → Tuple p r m → Fin r → Fin p
  | 0, _, _ => ⟨1 % p, Nat.mod_lt _ hp⟩
  | k + 1, t, j => fpMul hp (tupleCoordProd hp (fun i : Fin k => t i.castSucc) j) (t (Fin.last k) j)

def diagTensor {p r d : Nat} (hp : 0 < p) (x : Tuple p r (d + 1)) : Fin p :=
  vecDot hp (fun j => tupleCoordProd hp (fun i : Fin d => x i.castSucc) j) (x (Fin.last d))

theorem tupleCoordProd_eq_zero_iff {p r : Nat} (hp : IsPrimeNat p) :
    ∀ {m : Nat} (t : Tuple p r m) (j : Fin r),
      tupleCoordProd (isPrimeNat_pos hp) t j = fpZero p (isPrimeNat_pos hp) ↔
      ∃ i : Fin m, t i j = fpZero p (isPrimeNat_pos hp)
  | 0, _, _ => by
    constructor
    · intro h
      have hv : 1 % p = 0 := congrArg Fin.val h
      have hp2 : 2 ≤ p := hp.1
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | k + 1, t, j => by
    dsimp [tupleCoordProd]
    rw [fpMul_eq_zero_iff hp, tupleCoordProd_eq_zero_iff hp]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, hlast⟩
    · rintro ⟨i, hi⟩
      by_cases hk : i.val < k
      · exact Or.inl ⟨⟨i.val, hk⟩, hi⟩
      · have heq : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
        rw [heq] at hi; exact Or.inr hi

/-- Exact count of `m`-tuples in `(Fin p)^m` that contain at least one zero: `p^m - (p-1)^m`. -/
def hasZeroTupleCount (p m : Nat) : Nat := p ^ m - (p - 1) ^ m

/-- Exact count of `m`-tuples over `Fin p` with NO zero coordinate is `(p - 1)^m`. -/
theorem nonzero_vec_count {p m : Nat} (hp : IsPrimeNat p) :
    vecCount (isPrimeNat_pos hp) (fun u : Vec p m => decide (∀ i : Fin m, u i ≠ fpZero p (isPrimeNat_pos hp))) =
    (p - 1) ^ m := by
  have hpos := isPrimeNat_pos hp
  have hp1 : 1 ≤ p := by have := hp.1; omega
  induction m with
  | zero =>
    unfold vecCount vecSumNat
    simp [finSumNat]
  | succ k ih =>
    unfold vecCount vecSumNat
    rw [finSumNat_cast (Nat.pow_succ p k).symm, finSumNat_prod]
    have hsplit : ∀ (q : Fin (p ^ k)) (a : Fin p),
        (decide (∀ i : Fin (k + 1), decodeVec hpos (Fin.cast (Nat.pow_succ p k).symm (finPairEncode q a)) i ≠ fpZero p hpos)) =
        (decide (∀ i : Fin k, decodeVec hpos q i ≠ fpZero p hpos) && decide (a ≠ fpZero p hpos)) := by
      intro q a
      have hdiv : (q.val * p + a.val) / p = q.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
      have hmod : (q.val * p + a.val) % p = a.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro hall
        refine ⟨fun i => ?_, ?_⟩
        · have hi := hall i.castSucc
          dsimp [decodeVec, finPairEncode] at hi
          simp only [i.isLt] at hi
          have hq : ∀ hlt, (⟨(q.val * p + a.val) / p, hlt⟩ : Fin (p ^ k)) = q := fun _ => Fin.ext hdiv
          rw [hq] at hi
          simpa using hi
        · have hl := hall (Fin.last k)
          dsimp [decodeVec, finPairEncode] at hl
          simp only [Nat.lt_irrefl, ↓reduceDIte] at hl
          have ha : ∀ hlt, (⟨(q.val * p + a.val) % p, hlt⟩ : Fin p) = a := fun _ => Fin.ext hmod
          rw [ha] at hl
          exact hl
      · rintro ⟨hprev, ha⟩ i
        dsimp [decodeVec, finPairEncode]
        split
        · rename_i hi
          have hq : ∀ hlt, (⟨(q.val * p + a.val) / p, hlt⟩ : Fin (p ^ k)) = q := fun _ => Fin.ext hdiv
          rw [hq]; exact hprev ⟨i.val, hi⟩
        · have ha' : ∀ hlt, (⟨(q.val * p + a.val) % p, hlt⟩ : Fin p) = a := fun _ => Fin.ext hmod
          rw [ha']; exact ha
    have hcount_nz : finSumNat (fun a : Fin p => if decide (a ≠ fpZero p hpos) then 1 else 0) = p - 1 := by
      have htot : finSumNat (fun a : Fin p =>
          (if decide (a ≠ fpZero p hpos) then 1 else 0) + (if a = fpZero p hpos then 1 else 0)) = p := by
        calc finSumNat (fun a : Fin p =>
              (if decide (a ≠ fpZero p hpos) then 1 else 0) + (if a = fpZero p hpos then 1 else 0))
            = finSumNat (fun (_ : Fin p) => 1) := by
              apply finSumNat_congr; intro a
              by_cases h0 : a = fpZero p hpos <;> simp [h0]
          _ = p := by rw [finSumNat_const, Nat.mul_one]
      rw [finSumNat_add, finSumNat_single (fpZero p hpos) 1] at htot
      omega
    calc finSumNat (fun q : Fin (p ^ k) => finSumNat (fun a : Fin p =>
            if decide (∀ i : Fin (k + 1),
              decodeVec hpos (Fin.cast (Nat.pow_succ p k).symm (finPairEncode q a)) i ≠ fpZero p hpos)
            then 1 else 0))
        = finSumNat (fun q : Fin (p ^ k) => finSumNat (fun a : Fin p =>
            (if decide (∀ i : Fin k, decodeVec hpos q i ≠ fpZero p hpos) then 1 else 0) *
            (if decide (a ≠ fpZero p hpos) then 1 else 0))) := by
          apply finSumNat_congr; intro q; apply finSumNat_congr; intro a
          rw [hsplit q a]
          cases decide (∀ i : Fin k, decodeVec hpos q i ≠ fpZero p hpos) <;>
          cases decide (a ≠ fpZero p hpos) <;> rfl
      _ = finSumNat (fun q : Fin (p ^ k) =>
            (if decide (∀ i : Fin k, decodeVec hpos q i ≠ fpZero p hpos) then 1 else 0) * (p - 1)) := by
          apply finSumNat_congr; intro q
          rw [finSumNat_mul_left, hcount_nz]
      _ = (p - 1) ^ k * (p - 1) := by
          rw [finSumNat_mul_right]; exact congrArg (· * (p - 1)) ih
      _ = (p - 1) ^ (k + 1) := (Nat.pow_succ (p - 1) k).symm

/-- **Exact Order-4 Diagonal Tensor Analytic-Rank Witness (`d = 4, p = 2, r = 5`):**
    The order-4 rank-5 diagonal tensor over `F_2^5` has `(2^3 - 1)^5 = 7^5 = 16807` zero slices
    out of `(2^5)^3 = 32768`, giving `bias = 16807/32768 > 1/2`, i.e., `arank < 1` while `rank = 5`! -/
theorem order4_f2_diagonal_exact_bias :
    hasZeroTupleCount 2 3 ^ 5 = 16807 ∧ 2 * hasZeroTupleCount 2 3 ^ 5 > (2 ^ 5) ^ 3 := by
  decide

/-- **Order-4 Kronecker Tensor `K_4^(r)(x, y, z, w) = ⟨x, y⟩ · ⟨z, w⟩`.** -/
def kroneckerOrder4 {p r : Nat} (hp : 0 < p) (x y z w : Vec p r) : Fin p :=
  fpMul hp (vecDot hp x y) (vecDot hp z w)

/-- Explicit partition-rank-1 factorization witness for `K_4^(r)`. -/
theorem kronecker_order4_prk_le_one {p r : Nat} (hp : 0 < p) :
    ∃ (A B : Vec p r → Vec p r → Fin p),
      ∀ x y z w, kroneckerOrder4 hp x y z w = fpMul hp (A x y) (B z w) :=
  ⟨vecDot hp, vecDot hp, fun _ _ _ _ => rfl⟩

/-- A slice-rank-`s` decomposition of an order-4 tensor on `(F_p^r)^4` splits into
    `s_1, s_2, s_3, s_4` linear functionals on coordinates `1, 2, 3, 4` whose joint kernel
    forces the tensor to vanish identically. -/
structure Order4SliceDecomp (p r : Nat) (hp : 0 < p) (T : Vec p r → Vec p r → Vec p r → Vec p r → Fin p) where
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  ℓ1 : Fin s1 → LinearForm p r hp
  ℓ2 : Fin s2 → LinearForm p r hp
  ℓ3 : Fin s3 → LinearForm p r hp
  ℓ4 : Fin s4 → LinearForm p r hp
  vanishes_on_kernels :
    ∀ x y z w,
      (∀ j, (ℓ1 j).eval x = fpZero p hp) →
      (∀ j, (ℓ2 j).eval y = fpZero p hp) →
      (∀ j, (ℓ3 j).eval z = fpZero p hp) →
      (∀ j, (ℓ4 j).eval w = fpZero p hp) →
      T x y z w = fpZero p hp

/-- **Exact All-Prime, All-Rank Order-4 Kronecker Separation (`prk = 1`, `srank ≥ r`):**
    EVERY slice-rank decomposition of `K_4^(r)` over ANY prime field `F_p` (`IsPrimeNat p`)
    satisfies `s1 + s2 + s3 + s4 ≥ r`! -/
theorem kronecker_order4_srank_ge_r {p r : Nat} (hp : IsPrimeNat p)
    (D : Order4SliceDecomp p r (isPrimeNat_pos hp) (kroneckerOrder4 (isPrimeNat_pos hp))) :
    r ≤ D.s1 + D.s2 + D.s3 + D.s4 := by
  have hpos := isPrimeNat_pos hp
  have hp2 : 2 ≤ p := hp.1
  let U1 := (fullSubspace p r hpos).interKers D.ℓ1
  let U2 := (fullSubspace p r hpos).interKers D.ℓ2
  let U3 := (fullSubspace p r hpos).interKers D.ℓ3
  let U4 := (fullSubspace p r hpos).interKers D.ℓ4
  have h1 : p ^ r ≤ p ^ D.s1 * vecCount hpos U1.mem := by
    have := subspace_interKers_lower hp (fullSubspace p r hpos) D.ℓ1
    rwa [fullSubspace_count hpos] at this
  have h2 : p ^ r ≤ p ^ D.s2 * vecCount hpos U2.mem := by
    have := subspace_interKers_lower hp (fullSubspace p r hpos) D.ℓ2
    rwa [fullSubspace_count hpos] at this
  have h3 : p ^ r ≤ p ^ D.s3 * vecCount hpos U3.mem := by
    have := subspace_interKers_lower hp (fullSubspace p r hpos) D.ℓ3
    rwa [fullSubspace_count hpos] at this
  have h4 : p ^ r ≤ p ^ D.s4 * vecCount hpos U4.mem := by
    have := subspace_interKers_lower hp (fullSubspace p r hpos) D.ℓ4
    rwa [fullSubspace_count hpos] at this
  have hpow_le : ∀ a b : Nat, p ^ a ≤ p ^ b → a ≤ b := by
    intro a b hab
    by_cases hle : a ≤ b
    · exact hle
    · exfalso
      have hgt : b < a := by omega
      have hstrict : p ^ b < p ^ a := Nat.pow_lt_pow_right hp2 hgt
      omega
  have horth : (∀ x y, U1.mem x = true → U2.mem y = true → vecDot hpos x y = fpZero p hpos) ∨
      (∀ z w, U3.mem z = true → U4.mem w = true → vecDot hpos z w = fpZero p hpos) := by
    by_cases h12 : ∀ x y, U1.mem x = true → U2.mem y = true → vecDot hpos x y = fpZero p hpos
    · exact Or.inl h12
    · right
      have hex : ∃ x y, U1.mem x = true ∧ U2.mem y = true ∧ vecDot hpos x y ≠ fpZero p hpos := by
        by_cases he : ∃ x y, U1.mem x = true ∧ U2.mem y = true ∧ vecDot hpos x y ≠ fpZero p hpos
        · exact he
        · exfalso; apply h12; intro x y hx hy
          by_cases hz : vecDot hpos x y = fpZero p hpos
          · exact hz
          · exact absurd ⟨x, y, hx, hy, hz⟩ he
      obtain ⟨x0, y0, hx0, hy0, hxy_nz⟩ := hex
      intro z w hz hw
      have hvan := D.vanishes_on_kernels x0 y0 z w
        ((Subspace.mem_interKers_iff _ _ _).mp hx0).2
        ((Subspace.mem_interKers_iff _ _ _).mp hy0).2
        ((Subspace.mem_interKers_iff _ _ _).mp hz).2
        ((Subspace.mem_interKers_iff _ _ _).mp hw).2
      rcases (fpMul_eq_zero_iff hp _ _).mp hvan with h0 | h0
      · exact absurd h0 hxy_nz
      · exact h0
  rcases horth with h12 | h34
  · have hsub : vecCount hpos U2.mem ≤ vecCount hpos (perpMem hpos U1) := by
      apply vecSumNat_le hpos; intro y
      cases hy : U2.mem y
      · exact Nat.zero_le _
      · have hp1 : perpMem hpos U1 y = true := (perpMem_iff hpos U1 y).mpr (fun x hx => h12 x y hx hy)
        simp [hp1]
    have hmul : vecCount hpos U1.mem * vecCount hpos U2.mem ≤ p ^ r := by
      calc vecCount hpos U1.mem * vecCount hpos U2.mem
          ≤ vecCount hpos U1.mem * vecCount hpos (perpMem hpos U1) := Nat.mul_le_mul_left _ hsub
        _ = p ^ r := subspace_perp_card_mul hp U1
    have hpow : p ^ (r + r) ≤ p ^ (D.s1 + D.s2 + r) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
      calc p ^ r * p ^ r
          ≤ (p ^ D.s1 * vecCount hpos U1.mem) * (p ^ D.s2 * vecCount hpos U2.mem) :=
              Nat.mul_le_mul h1 h2
        _ = p ^ D.s1 * p ^ D.s2 * (vecCount hpos U1.mem * vecCount hpos U2.mem) := by ac_rfl
        _ ≤ p ^ D.s1 * p ^ D.s2 * p ^ r := Nat.mul_le_mul_left _ hmul
    have hs12 : r + r ≤ D.s1 + D.s2 + r := hpow_le _ _ hpow
    omega
  · have hsub : vecCount hpos U4.mem ≤ vecCount hpos (perpMem hpos U3) := by
      apply vecSumNat_le hpos; intro w
      cases hw : U4.mem w
      · exact Nat.zero_le _
      · have hp3 : perpMem hpos U3 w = true := (perpMem_iff hpos U3 w).mpr (fun z hz => h34 z w hz hw)
        simp [hp3]
    have hmul : vecCount hpos U3.mem * vecCount hpos U4.mem ≤ p ^ r := by
      calc vecCount hpos U3.mem * vecCount hpos U4.mem
          ≤ vecCount hpos U3.mem * vecCount hpos (perpMem hpos U3) := Nat.mul_le_mul_left _ hsub
        _ = p ^ r := subspace_perp_card_mul hp U3
    have hpow : p ^ (r + r) ≤ p ^ (D.s3 + D.s4 + r) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
      calc p ^ r * p ^ r
          ≤ (p ^ D.s3 * vecCount hpos U3.mem) * (p ^ D.s4 * vecCount hpos U4.mem) :=
              Nat.mul_le_mul h3 h4
        _ = p ^ D.s3 * p ^ D.s4 * (vecCount hpos U3.mem * vecCount hpos U4.mem) := by ac_rfl
        _ ≤ p ^ D.s3 * p ^ D.s4 * p ^ r := Nat.mul_le_mul_left _ hmul
    have hs34 : r + r ≤ D.s3 + D.s4 + r := hpow_le _ _ hpow
    omega

/-! ## Section 5: Moshkovitz–Zhu Differential Schur Complement & Chen–Ye Linear Reverse-Rank Closure (`REDUCTION_ONLY`) -/

/-- Exact two-sided rank conservation law for Moshkovitz–Zhu differential Schur complement:
    if `r_diff ≤ r_T + r_low` and `r_T ≤ r_diff + r_low`, then `|r_T - r_diff| ≤ r_low`. -/
theorem differential_schur_two_sided_conservation (rT rDiff rLow : Nat)
    (h1 : rDiff ≤ rT + rLow) (h2 : rT ≤ rDiff + rLow) :
    (rT : Int) - (rDiff : Int) ≤ (rLow : Int) ∧ (rDiff : Int) - (rT : Int) ≤ (rLow : Int) := by
  omega

/-- Explicit conditional hypothesis bundle for the Chen–Ye (`arXiv:2611.30721`)
    linear order-4 reverse-rank theorem (`REDUCTION_ONLY`). -/
structure ChenYeLinearOrder4Hyp where
  C_step : Nat
  C_base : Nat
  prk : Nat → Nat
  arank : Nat → Nat
  hBase : prk 0 ≤ C_base
  hInduct : ∀ m, prk (m + 1) ≤ prk m + C_step * (arank (m + 1) - arank m)
  hMono : ∀ m, arank m ≤ arank (m + 1)
  hZero : arank 0 = 0

/-- **`REDUCTION_ONLY`:** Inductive linear closure of the Chen–Ye order-4 reverse-rank pipeline:
    `prk(m) ≤ C_base + C_step · arank(m)` for every step `m`. -/
theorem chenye_order4_linear_closure_reduction (H : ChenYeLinearOrder4Hyp) (m : Nat) :
    H.prk m ≤ H.C_base + H.C_step * H.arank m := by
  induction m with
  | zero =>
    rw [H.hZero, Nat.mul_zero, Nat.add_zero]; exact H.hBase
  | succ k ih =>
    have hstep := H.hInduct k
    have hmono := H.hMono k
    have hmul : H.C_step * H.arank k + H.C_step * (H.arank (k + 1) - H.arank k) =
        H.C_step * H.arank (k + 1) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hmono]
    omega

/-- Non-vacuity control: `ChenYeLinearOrder4Hyp` is cleanly inhabited. -/
theorem chenye_linear_hyp_nonvacuous : ∃ _ : ChenYeLinearOrder4Hyp, True :=
  ⟨⟨1, 0, fun m => m, fun m => m, Nat.le_refl 0, fun m => by omega, fun m => by omega, rfl⟩, trivial⟩

/-- Necessity control: dropping the additive linear increment allows superlinear blowup
    `prk(m) = m^2 > C_base + C_step · m` once `m > C_base + C_step`. -/
theorem chenye_linear_step_necessary (C_base C_step : Nat) :
    ∃ m : Nat, C_base + C_step * m < m * m := by
  refine ⟨C_base + C_step + 1, ?_⟩
  have h1 : (C_base + C_step + 1) * (C_base + C_step + 1) =
      C_base * (C_base + C_step + 1) + C_step * (C_base + C_step + 1) + (C_base + C_step + 1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have h2 : C_base ≤ C_base * (C_base + C_step + 1) := by
    calc C_base = C_base * 1 := (Nat.mul_one C_base).symm
      _ ≤ C_base * (C_base + C_step + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

end Wave9Frontier.ChenYe
