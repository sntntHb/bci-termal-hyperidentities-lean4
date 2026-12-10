/-
  BCITermalHyperidentities.lean
  Complete resolution of Iséki's Open Problem (4) (RIMS Kôkyûroku 1366, 2004, p. 89;
  also Movsisyan's Open Problem 14, Armenian J. Math. 10(4), 2018, p. 63)
  for the classes of BCI-algebras and BCH-algebras, plus the exact unary
  characterization for BCK-algebras and BCC-algebras.

  Self-contained pure Lean 4 (Init-only, zero external imports).
-/

namespace BCITermalHyperidentities

/-! ## Section 1: Elementary Number Theory (Euclid's Prime & Modular Inverse) -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ (d ∣ p)

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem dvd_fact {d n : Nat} (hd : 1 ≤ d) (hnd : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold fact
    by_cases h : d = n + 1
    · subst h; exact Nat.dvd_mul_right (n + 1) (fact n)
    · have hle : d ≤ n := by omega
      exact Nat.dvd_trans (ih hle) (Nat.dvd_mul_left (fact n) (n + 1))

private def minDivAux (m : Nat) : Nat → Nat → Nat
  | 0, _ => m
  | fuel + 1, d =>
    if m % d = 0 then d else minDivAux m fuel (d + 1)

private theorem minDivAux_dvd (m fuel d : Nat) (hd : 2 ≤ d) :
    minDivAux m fuel d ∣ m := by
  induction fuel generalizing d with
  | zero => exact Nat.dvd_refl m
  | succ fuel ih =>
    unfold minDivAux
    by_cases h : m % d = 0
    · simp [h]; exact Nat.dvd_of_mod_eq_zero h
    · simp [h]; exact ih (d + 1) (by omega)

private theorem minDivAux_ge (m fuel d : Nat) (hm : d ≤ m) :
    d ≤ minDivAux m fuel d := by
  induction fuel generalizing d with
  | zero => exact hm
  | succ fuel ih =>
    unfold minDivAux
    by_cases h : m % d = 0
    · simp [h]
    · simp [h]
      by_cases h2 : d + 1 ≤ m
      · have := ih (d + 1) h2; omega
      · have heq : d = m := by omega
        subst heq
        simp [Nat.mod_self] at h

private theorem minDivAux_le_any (m fuel d k : Nat)
    (hk1 : d ≤ k) (hk2 : k < d + fuel) (hkd : k ∣ m) :
    minDivAux m fuel d ≤ k := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
    unfold minDivAux
    by_cases h : m % d = 0
    · simp [h]; exact hk1
    · simp [h]
      have hne : d ≠ k := by
        intro heq; subst heq
        exact h (Nat.mod_eq_zero_of_dvd hkd)
      exact ih (d + 1) (by omega) (by omega)

private theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) :
    ∃ p, IsPrime p ∧ p ∣ m := by
  let p := minDivAux m m 2
  refine ⟨p, ⟨?_, ?_⟩, minDivAux_dvd m m 2 (by omega)⟩
  · exact minDivAux_ge m m 2 hm
  · intro d hd1 hd2 hdp
    have hdm : d ∣ m := Nat.dvd_trans hdp (minDivAux_dvd m m 2 (by omega))
    have hpm : p ≤ m := Nat.le_of_dvd (by omega) (minDivAux_dvd m m 2 (by omega))
    have hle : p ≤ d := minDivAux_le_any m m 2 d hd1 (by omega) hdm
    omega

theorem exists_prime_gt (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have hm : 2 ≤ fact n + 1 := by have := fact_pos n; omega
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd hm
  refine ⟨p, ?_, hp⟩
  cases Nat.lt_or_ge n p with
  | inl hlt => exact hlt
  | inr hpn =>
    exfalso
    have hpf : p ∣ fact n := dvd_fact (by have := hp.1; omega) hpn
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpf).mp hpd
    have hple1 : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hp1
    have := hp.1
    omega

private theorem prime_coprime {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  let g := Nat.gcd a p
  have hga : g ∣ a := Nat.gcd_dvd_left a p
  have hgp : g ∣ p := Nat.gcd_dvd_right a p
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left p ha0
  have hglea : g ≤ a := Nat.le_of_dvd ha0 hga
  by_cases hg1 : g = 1
  · exact hg1
  · exfalso
    exact hp.2 g (by omega) (by omega) hgp

private def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := b % (a + 1)
    let q := b / (a + 1)
    let (u, v) := extGcd r (a + 1)
    (v - (q : Int) * u, u)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

private theorem extGcd_spec (a b : Nat) :
    let (x, y) := extGcd a b
    x * (a : Int) + y * (b : Int) = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero =>
      simp [extGcd]
    | succ a =>
      unfold extGcd
      simp only
      have hrlt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.succ_pos a)
      have ih' := ih (b % (a + 1)) hrlt (a + 1)
      have hdiv : ((b % (a + 1) : Nat) : Int) + ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) = (b : Int) := by
        have h := Nat.mod_add_div b (a + 1)
        have h1 : (b % (a + 1) + (a + 1) * (b / (a + 1)) : Nat) = b := h
        have h2 : ((b % (a + 1) : Nat) : Int) + ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) = (b : Int) := by
          exact_mod_cast h1
        rw [Int.mul_comm ((b / (a + 1) : Nat) : Int) ((a + 1 : Nat) : Int)]
        exact h2
      have hgcd : Nat.gcd (b % (a + 1)) (a + 1) = Nat.gcd (a + 1) b :=
        (Nat.gcd_rec (a + 1) b).symm
      generalize extGcd (b % (a + 1)) (a + 1) = p at ih' ⊢
      rcases p with ⟨u, v⟩
      simp only at ih' ⊢
      rw [← hgcd, ← ih']
      have h1 : (v - ((b / (a + 1) : Nat) : Int) * u) * ((a + 1 : Nat) : Int) =
          v * ((a + 1 : Nat) : Int) - ((b / (a + 1) : Nat) : Int) * u * ((a + 1 : Nat) : Int) :=
        Int.sub_mul _ _ _
      have h2 : u * ((b % (a + 1) : Nat) : Int) =
          u * ((b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) := by
        congr 1; omega
      have h3 : u * ((b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) =
          u * (b : Int) - u * (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) :=
        Int.mul_sub _ _ _
      have h4 : ((b / (a + 1) : Nat) : Int) * u * ((a + 1 : Nat) : Int) =
          u * (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) := by
        rw [Int.mul_comm ((b / (a + 1) : Nat) : Int) u, Int.mul_assoc]
      rw [h1, h2, h3, h4]
      omega

theorem exists_mod_inv {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    ∃ c, c < p ∧ (c * a) % p = 1 := by
  have hcop : Nat.gcd a p = 1 := prime_coprime hp ha0 hap
  have hspec := extGcd_spec a p
  generalize extGcd a p = xy at hspec
  rcases xy with ⟨x, y⟩
  simp only at hspec
  rw [hcop] at hspec
  have hp2 : 2 ≤ p := hp.1
  have hp0 : (0 : Int) < (p : Int) := by omega
  let cInt := x % (p : Int)
  have hc0 : 0 ≤ cInt := Int.emod_nonneg x (by omega)
  have hcp : cInt < (p : Int) := Int.emod_lt_of_pos x hp0
  let c := cInt.toNat
  have hc_eq : (c : Int) = cInt := Int.toNat_of_nonneg hc0
  refine ⟨c, by omega, ?_⟩
  have hmod : ((c : Int) * (a : Int)) % (p : Int) = 1 := by
    rw [hc_eq]
    have h1 : (x % (p : Int) * (a : Int)) % (p : Int) = (x * (a : Int)) % (p : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : x * (a : Int) = 1 + (-y) * (p : Int) := by
      have : (-y) * (p : Int) = -(y * (p : Int)) := Int.neg_mul y (p : Int)
      omega
    rw [h2, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hnat : (((c * a) % p : Nat) : Int) = ((c : Int) * (a : Int)) % (p : Int) := rfl
  omega

/-- Key separation lemma: for prime `p > M * M` and `2 ≤ a, a' ≤ M` with `(c * a) % p = 1`,
    `(c * (p - a')) % p > p - a'` holds if and only if `a ∣ a'`. -/
theorem prime_sep_lemma {p M a a' c : Nat}
    (hpM : M * M < p) (ha2 : 2 ≤ a) (haM : a ≤ M)
    (ha'2 : 2 ≤ a') (ha'M : a' ≤ M) (hca : (c * a) % p = 1) :
    p - a' < (c * (p - a')) % p ↔ a ∣ a' := by
  have hp_gt_M : M < p := by
    have : M ≤ M * M := Nat.le_mul_self M
    omega
  constructor
  · intro hgt
    let r := p - (c * (p - a')) % p
    have hr_pos : 1 ≤ r := by
      have hlt : (c * (p - a')) % p < p := Nat.mod_lt _ (by omega)
      omega
    have hr_lt : r < a' := by omega
    have hrM : r < M := by omega
    -- c * (p - a') + r ≡ 0 (mod p), hence (c * a') % p = r % p = r
    have hsum : (c * (p - a') + r) % p = 0 := by
      have hlt : (c * (p - a')) % p < p := Nat.mod_lt _ (by omega)
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r < p)]
      have : (c * (p - a')) % p + r = p := by omega
      rw [this, Nat.mod_self]
    have hca'_mod : (c * a') % p = r := by
      have h1 : c * (p - a') + c * a' = c * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : (c * (p - a') + c * a') % p = 0 := by
        rw [h1, Nat.mul_mod_left]
      have h3 : (c * (p - a')) % p + (c * a') % p = p := by
        have hlt1 : (c * (p - a')) % p < p := Nat.mod_lt _ (by omega)
        have hlt2 : (c * a') % p < p := Nat.mod_lt _ (by omega)
        rw [Nat.add_mod] at h2
        by_cases hz : (c * (p - a')) % p = 0
        · omega
        · by_cases hsum2 : (c * (p - a')) % p + (c * a') % p < p
          · rw [Nat.mod_eq_of_lt hsum2] at h2; omega
          · have hsub : ((c * (p - a')) % p + (c * a') % p) % p =
                (c * (p - a')) % p + (c * a') % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h2; omega
      omega
    -- Multiply by a: (a * r) % p = (a * (c * a')) % p = ((c * a) * a') % p = a' % p = a'
    have har_mod : (a * r) % p = a' := by
      calc (a * r) % p
          = (a * ((c * a') % p)) % p := by rw [hca'_mod]
        _ = (a * (c * a')) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((c * a) * a') % p := by
            have : a * (c * a') = (c * a) * a' := by
              rw [Nat.mul_comm c a, Nat.mul_assoc]
            rw [this]
        _ = (((c * a) % p) * (a' % p)) % p := Nat.mul_mod _ _ _
        _ = (1 * (a' % p)) % p := by rw [hca]
        _ = a' % p := by rw [Nat.one_mul, Nat.mod_mod]
        _ = a' := Nat.mod_eq_of_lt (by omega)
    have har_lt : a * r < p := by
      have : a * r ≤ M * M := Nat.mul_le_mul haM (by omega)
      omega
    rw [Nat.mod_eq_of_lt har_lt] at har_mod
    exact ⟨r, har_mod.symm⟩
  · rintro ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero => simp at hq; omega
      | succ q' => omega
    have hq_lt : q < a' := by
      have : 2 * q ≤ a * q := Nat.mul_le_mul_right q ha2
      omega
    have h1 : c * (p - a') + q = c * p - c * a' + q := by
      rw [Nat.mul_sub]
    -- Show (c * a') % p = q
    have hca'_mod : (c * a') % p = q := by
      calc (c * a') % p
          = (c * (a * q)) % p := by rw [hq]
        _ = ((c * a) * q) % p := by rw [Nat.mul_assoc]
        _ = (((c * a) % p) * (q % p)) % p := Nat.mul_mod _ _ _
        _ = (1 * (q % p)) % p := by rw [hca]
        _ = q % p := by rw [Nat.one_mul, Nat.mod_mod]
        _ = q := Nat.mod_eq_of_lt (by omega)
    have hsum : (c * (p - a') + c * a') % p = 0 := by
      have : c * (p - a') + c * a' = c * p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      rw [this, Nat.mul_mod_left]
    have hmod_val : (c * (p - a')) % p = p - q := by
      have hlt1 : (c * (p - a')) % p < p := Nat.mod_lt _ (by omega)
      rw [Nat.add_mod, hca'_mod] at hsum
      by_cases hsum2 : (c * (p - a')) % p + q < p
      · rw [Nat.mod_eq_of_lt hsum2] at hsum; omega
      · have hsub : ((c * (p - a')) % p + q) % p = (c * (p - a')) % p + q - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hsum; omega
    rw [hmod_val]
    omega

/-! ## Section 2: BCI-, BCH-, BCK-, and BCC-Algebras -/

/-- Exact Definition 1 of K. Iséki (RIMS Kôkyûroku 1366, 2004, p. 82) with
    the standard BCI-1 axiom `(x * y) * (x * z) ≤ z * y`. -/
structure BCIAlgebra (α : Type u) where
  mul : α → α → α
  zero : α
  le : α → α → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y
  bci1 : ∀ x y z, le (mul (mul x y) (mul x z)) (mul z y)
  bci2 : ∀ x y, le (mul x (mul x y)) y
  bci3 : ∀ x, mul x x = zero
  bci4 : ∀ x y, mul x y = zero ↔ le x y
  bci5 : ∀ x, le x zero → x = zero

/-- Standard Hu–Li (1983) definition of a BCH-algebra. -/
structure BCHAlgebra (α : Type u) where
  mul : α → α → α
  zero : α
  bch1 : ∀ x, mul x x = zero
  bch2 : ∀ x y, mul x y = zero → mul y x = zero → x = y
  bch3 : ∀ x y z, mul (mul x y) z = mul (mul x z) y

/-- Standard Iséki definition of a BCK-algebra (BCI + `0 * x = 0`). -/
structure BCKAlgebra (α : Type u) extends BCIAlgebra α where
  bck5 : ∀ x, mul zero x = zero

/-- Standard Komori (1984) definition of a BCC-algebra. -/
structure BCCAlgebra (α : Type u) where
  mul : α → α → α
  zero : α
  bcc1 : ∀ x y z, mul (mul (mul x y) (mul z y)) (mul x z) = zero
  bcc2 : ∀ x, mul x x = zero
  bcc3 : ∀ x, mul zero x = zero
  bcc4 : ∀ x, mul x zero = x
  bcc5 : ∀ x y, mul x y = zero → mul y x = zero → x = y

namespace BCIAlgebra

variable {α : Type u} (A : BCIAlgebra α)

theorem mul_zero (x : α) : A.mul x A.zero = x := by
  have h1 : A.le (A.mul x A.zero) x := by
    have h2' := A.bci2 x x
    rw [A.bci3] at h2'
    exact h2'
  have h2 : A.le x (A.mul x A.zero) := by
    have h5 : A.le (A.mul x (A.mul x A.zero)) A.zero := A.bci2 x A.zero
    have h6 : A.mul x (A.mul x A.zero) = A.zero := A.bci5 _ h5
    exact (A.bci4 x (A.mul x A.zero)).mp h6
  exact A.le_antisymm _ _ h1 h2

theorem le_mul_left {x y : α} (z : α) (h : A.le x y) : A.le (A.mul z y) (A.mul z x) := by
  have h1 := A.bci1 z y x
  rw [(A.bci4 x y).mpr h] at h1
  have h2 : A.mul (A.mul z y) (A.mul z x) = A.zero := A.bci5 _ h1
  exact (A.bci4 _ _).mp h2

theorem le_mul_right {x y : α} (z : α) (h : A.le x y) : A.le (A.mul x z) (A.mul y z) := by
  -- ((x * z) * (y * z)) ≤ (y * x)? No: use BCI 1 with (x, z, y) and le_mul_left!
  -- First prove (x * z) * (y * z) ≤ x * y:
  -- Actually: (x * z) * (x * y) ≤ y * z (BCI 1), so if x ≤ y then x * y = 0,
  -- so (x * z) * 0 ≤ y * z, i.e., x * z ≤ y * z!
  have h1 := A.bci1 x z y
  rw [(A.bci4 x y).mpr h, A.mul_zero] at h1
  exact h1

theorem perm_rule (x y z : α) : A.mul (A.mul x y) z = A.mul (A.mul x z) y := by
  have half : ∀ a b c : α, A.le (A.mul (A.mul a b) c) (A.mul (A.mul a c) b) := by
    intro a b c
    have h1 : A.le (A.mul a (A.mul a c)) c := A.bci2 a c
    have h2 : A.le (A.mul (A.mul a b) c) (A.mul (A.mul a b) (A.mul a (A.mul a c))) :=
      A.le_mul_left (A.mul a b) h1
    have h3 : A.le (A.mul (A.mul a b) (A.mul a (A.mul a c))) (A.mul (A.mul a c) b) :=
      A.bci1 a b (A.mul a c)
    exact A.le_trans _ _ _ h2 h3
  exact A.le_antisymm _ _ (half x y z) (half x z y)

/-- Every BCI-algebra is a BCH-algebra. -/
def toBCHAlgebra : BCHAlgebra α where
  mul := A.mul
  zero := A.zero
  bch1 := A.bci3
  bch2 := fun x y h1 h2 => A.le_antisymm x y ((A.bci4 x y).mp h1) ((A.bci4 y x).mp h2)
  bch3 := A.perm_rule

end BCIAlgebra

/-! ## Section 3: The Borrow-Subtraction BCI-Algebra `BorrowBCI N` -/

abbrev BorrowElem (N : Nat) := Nat × Fin N

def borrowMul (N : Nat) (hN : 0 < N) (x y : BorrowElem N) : BorrowElem N :=
  (x.1 - y.1 - (if y.2.val > x.2.val then 1 else 0),
   ⟨(x.2.val + N - y.2.val) % N, Nat.mod_lt _ hN⟩)

def borrowLe (N : Nat) (x y : BorrowElem N) : Prop :=
  x.2 = y.2 ∧ x.1 ≤ y.1

private theorem sub_mod_eq_zero_iff {N a b : Nat} (ha : a < N) (hb : b < N) :
    (a + N - b) % N = 0 ↔ a = b := by
  constructor
  · intro h
    by_cases hle : b ≤ a
    · have h1 : a + N - b = (a - b) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro h; subst h
    have : a + N - a = N := by omega
    rw [this, Nat.mod_self]

private theorem sub_mod_val_ge {N a b : Nat} (ha : a < N) (_hb : b < N) (h : b ≤ a) :
    (a + N - b) % N = a - b := by
  have h1 : a + N - b = (a - b) + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem sub_mod_val_lt {N a b : Nat} (_ha : a < N) (hb : b < N) (h : a < b) :
    (a + N - b) % N = a + N - b :=
  Nat.mod_eq_of_lt (by omega)

private theorem sub_mod_sub_cancel {N a b : Nat} (ha : a < N) (hb : b < N) :
    (a + N - (a + N - b) % N) % N = b := by
  by_cases h : b ≤ a
  · rw [sub_mod_val_ge ha hb h]
    have h1 : a + N - (a - b) = b + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · rw [sub_mod_val_lt ha hb (by omega)]
    have h1 : a + N - (a + N - b) = b := by omega
    rw [h1, Nat.mod_eq_of_lt hb]

private theorem sub_mod_bci1_snd {N a b c : Nat} (ha : a < N) (hb : b < N) (hc : c < N) :
    ((a + N - b) % N + N - (a + N - c) % N) % N = (c + N - b) % N := by
  have hN : 0 < N := by omega
  by_cases hba : b ≤ a <;> by_cases hca : c ≤ a
  · rw [sub_mod_val_ge ha hb hba, sub_mod_val_ge ha hc hca]
    by_cases hbc : b ≤ c
    · rw [sub_mod_val_ge hc hb hbc]
      have h1 : (a - b) + N - (a - c) = (c - b) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [sub_mod_val_lt hc hb (by omega)]
      have h1 : (a - b) + N - (a - c) = c + N - b := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  · rw [sub_mod_val_ge ha hb hba, sub_mod_val_lt ha hc (by omega)]
    rw [sub_mod_val_ge hc hb (by omega)]
    have h1 : (a - b) + N - (a + N - c) = c - b := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  · rw [sub_mod_val_lt ha hb (by omega), sub_mod_val_ge ha hc hca]
    rw [sub_mod_val_lt hc hb (by omega)]
    have h1 : (a + N - b) + N - (a - c) = (c + N - b) + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [sub_mod_val_lt ha hb (by omega), sub_mod_val_lt ha hc (by omega)]
    by_cases hbc : b ≤ c
    · rw [sub_mod_val_ge hc hb hbc]
      have h1 : (a + N - b) + N - (a + N - c) = (c - b) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [sub_mod_val_lt hc hb (by omega)]
      have h1 : (a + N - b) + N - (a + N - c) = c + N - b := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- For every `N > 0`, `BorrowElem N` with `borrowMul` is a BCI-algebra. -/
def borrowBCI (N : Nat) (hN : 0 < N) : BCIAlgebra (BorrowElem N) where
  mul := borrowMul N hN
  zero := (0, ⟨0, hN⟩)
  le := borrowLe N
  le_refl := fun _ => ⟨rfl, Nat.le_refl _⟩
  le_trans := fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, Nat.le_trans h1.2 h2.2⟩
  le_antisymm := fun x y h1 h2 => Prod.ext (Nat.le_antisymm h1.2 h2.2) h1.1
  bci1 := fun x y z => by
    refine ⟨Fin.ext (sub_mod_bci1_snd x.2.isLt y.2.isLt z.2.isLt), ?_⟩
    simp only [borrowMul]
    have hx := x.2.isLt
    have hy := y.2.isLt
    have hz := z.2.isLt
    by_cases hxy : y.2.val ≤ x.2.val <;> by_cases hxz : z.2.val ≤ x.2.val
    · have h1 : ¬ (y.2.val > x.2.val) := by omega
      have h2 : ¬ (z.2.val > x.2.val) := by omega
      simp only [sub_mod_val_ge hx hy hxy, sub_mod_val_ge hx hz hxz, h1, h2, ↓reduceIte, Nat.sub_zero]
      by_cases hyz : y.2.val ≤ z.2.val
      · have h3 : ¬ (x.2.val - z.2.val > x.2.val - y.2.val) := by omega
        have h4 : ¬ (y.2.val > z.2.val) := by omega
        simp only [h3, h4, ↓reduceIte, Nat.sub_zero]
        omega
      · have h3 : x.2.val - z.2.val > x.2.val - y.2.val := by omega
        have h4 : y.2.val > z.2.val := by omega
        simp only [h3, h4, ↓reduceIte]
        omega
    · have h1 : ¬ (y.2.val > x.2.val) := by omega
      have h2 : z.2.val > x.2.val := by omega
      have h3 : x.2.val + N - z.2.val > x.2.val - y.2.val := by omega
      have h4 : ¬ (y.2.val > z.2.val) := by omega
      simp only [sub_mod_val_ge hx hy hxy, sub_mod_val_lt hx hz (by omega),
                 h1, h2, h3, h4, ↓reduceIte, Nat.sub_zero]
      omega
    · have h1 : y.2.val > x.2.val := by omega
      have h2 : ¬ (z.2.val > x.2.val) := by omega
      have h3 : ¬ (x.2.val - z.2.val > x.2.val + N - y.2.val) := by omega
      have h4 : y.2.val > z.2.val := by omega
      simp only [sub_mod_val_lt hx hy (by omega), sub_mod_val_ge hx hz hxz,
                 h1, h2, h3, h4, ↓reduceIte, Nat.sub_zero]
      omega
    · have h1 : y.2.val > x.2.val := by omega
      have h2 : z.2.val > x.2.val := by omega
      simp only [sub_mod_val_lt hx hy (by omega), sub_mod_val_lt hx hz (by omega), h1, h2, ↓reduceIte]
      by_cases hyz : y.2.val ≤ z.2.val
      · have h3 : ¬ (x.2.val + N - z.2.val > x.2.val + N - y.2.val) := by omega
        have h4 : ¬ (y.2.val > z.2.val) := by omega
        simp only [h3, h4, ↓reduceIte, Nat.sub_zero]
        omega
      · have h3 : x.2.val + N - z.2.val > x.2.val + N - y.2.val := by omega
        have h4 : y.2.val > z.2.val := by omega
        simp only [h3, h4, ↓reduceIte]
        omega
  bci2 := fun x y => by
    refine ⟨Fin.ext (sub_mod_sub_cancel x.2.isLt y.2.isLt), ?_⟩
    simp only [borrowMul]
    have hx := x.2.isLt
    have hy := y.2.isLt
    by_cases hxy : y.2.val ≤ x.2.val
    · have h1 : ¬ (y.2.val > x.2.val) := by omega
      have h2 : ¬ (x.2.val - y.2.val > x.2.val) := by omega
      simp only [sub_mod_val_ge hx hy hxy, h1, h2, ↓reduceIte, Nat.sub_zero]
      omega
    · have h1 : y.2.val > x.2.val := by omega
      have h2 : x.2.val + N - y.2.val > x.2.val := by omega
      simp only [sub_mod_val_lt hx hy (by omega), h1, h2, ↓reduceIte]
      omega
  bci3 := fun x => by
    apply Prod.ext
    · simp [borrowMul]
    · apply Fin.ext
      simp only [borrowMul]
      exact (sub_mod_eq_zero_iff x.2.isLt x.2.isLt).mpr rfl
  bci4 := fun x y => by
    constructor
    · intro h
      have hfst : (borrowMul N hN x y).1 = 0 := congrArg Prod.fst h
      have hsnd : (borrowMul N hN x y).2.val = 0 := congrArg (fun p => p.2.val) h
      simp only [borrowMul] at hfst hsnd
      have heq : x.2.val = y.2.val := (sub_mod_eq_zero_iff x.2.isLt y.2.isLt).mp hsnd
      have hng : ¬ (y.2.val > x.2.val) := by omega
      simp only [hng, ↓reduceIte, Nat.sub_zero] at hfst
      exact ⟨Fin.ext heq, by omega⟩
    · rintro ⟨heq, hle⟩
      apply Prod.ext
      · simp only [borrowMul, heq]
        have hng : ¬ (y.2.val > y.2.val) := by omega
        simp only [hng, ↓reduceIte, Nat.sub_zero]
        omega
      · apply Fin.ext
        simp only [borrowMul, heq]
        exact (sub_mod_eq_zero_iff y.2.isLt y.2.isLt).mpr rfl
  bci5 := fun x ⟨heq, hle⟩ => Prod.ext (by omega) heq

/-! ## Section 4: BCI Terms, Hyperterms, and Termal Hyperidentities -/

/-- Pure terms in the signature `(*, 0)` of BCI, BCH, BCK, and BCC algebras. -/
inductive BCITerm (r : Nat) : Type where
  | zero : BCITerm r
  | var : Fin r → BCITerm r
  | mul : BCITerm r → BCITerm r → BCITerm r

def BCITerm.eval {α : Type u} (A : BCIAlgebra α) : BCITerm r → (Fin r → α) → α
  | .zero, _ => A.zero
  | .var i, xs => xs i
  | .mul t₁ t₂, xs => A.mul (t₁.eval A xs) (t₂.eval A xs)

def BCITerm.evalBCH {α : Type u} (A : BCHAlgebra α) : BCITerm r → (Fin r → α) → α
  | .zero, _ => A.zero
  | .var i, xs => xs i
  | .mul t₁ t₂, xs => A.mul (t₁.evalBCH A xs) (t₂.evalBCH A xs)

theorem BCITerm.eval_toBCH {α : Type u} (A : BCIAlgebra α) (t : BCITerm r) (xs : Fin r → α) :
    t.evalBCH A.toBCHAlgebra xs = t.eval A xs := by
  induction t with
  | zero => rfl
  | var i => rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [evalBCH, eval, ih₁, ih₂]
    rfl

/-- Hyperterms built from object variables `Nat` and functional variables `f : Nat`
    of positive arity `arity f + 1 ≥ 1`. -/
inductive HyperTerm (arity : Nat → Nat) : Type where
  | var : Nat → HyperTerm arity
  | app : (f : Nat) → (Fin (arity f + 1) → HyperTerm arity) → HyperTerm arity

def HyperTerm.eval {arity : Nat → Nat} {α : Type u} (A : BCIAlgebra α)
    (σ : ∀ f, BCITerm (arity f + 1)) (env : Nat → α) : HyperTerm arity → α
  | .var k => env k
  | .app f args => (σ f).eval A (fun i => (args i).eval A σ env)

def HyperTerm.evalBCH {arity : Nat → Nat} {α : Type u} (A : BCHAlgebra α)
    (σ : ∀ f, BCITerm (arity f + 1)) (env : Nat → α) : HyperTerm arity → α
  | .var k => env k
  | .app f args => (σ f).evalBCH A (fun i => (args i).evalBCH A σ env)

theorem HyperTerm.eval_toBCH {arity : Nat → Nat} {α : Type u} (A : BCIAlgebra α)
    (σ : ∀ f, BCITerm (arity f + 1)) (env : Nat → α) (w : HyperTerm arity) :
    w.evalBCH A.toBCHAlgebra σ env = w.eval A σ env := by
  induction w with
  | var k => rfl
  | app f args ih =>
    simp only [evalBCH, eval]
    rw [BCITerm.eval_toBCH]
    congr 1
    funext i
    exact ih i

/-- Evaluation of a hyperterm in an arbitrary algebra `(β, ops)` of signature `arity`. -/
def HyperTerm.evalAlg {arity : Nat → Nat} {β : Type u}
    (ops : ∀ f, (Fin (arity f + 1) → β) → β) (env : Nat → β) : HyperTerm arity → β
  | .var k => env k
  | .app f args => ops f (fun i => (args i).evalAlg ops env)

/-- A hyperidentity `w₁ = w₂` is a termal hyperidentity of the class of BCI-algebras
    iff it holds for every BCI-algebra `A`, every assignment `σ` of BCI term operations
    of matching arities, and every object-variable assignment `env`. -/
def IsTermalHyperidentityBCI (arity : Nat → Nat) (w₁ w₂ : HyperTerm arity) : Prop :=
  ∀ (α : Type) (A : BCIAlgebra α) (σ : ∀ f, BCITerm (arity f + 1)) (env : Nat → α),
    w₁.eval A σ env = w₂.eval A σ env

/-- Analogous definition for the class of BCH-algebras. -/
def IsTermalHyperidentityBCH (arity : Nat → Nat) (w₁ w₂ : HyperTerm arity) : Prop :=
  ∀ (α : Type) (A : BCHAlgebra α) (σ : ∀ f, BCITerm (arity f + 1)) (env : Nat → α),
    w₁.evalBCH A σ env = w₂.evalBCH A σ env

theorem bch_termal_implies_bci {arity : Nat → Nat} {w₁ w₂ : HyperTerm arity}
    (h : IsTermalHyperidentityBCH arity w₁ w₂) :
    IsTermalHyperidentityBCI arity w₁ w₂ := by
  intro α A σ env
  have h1 := h α A.toBCHAlgebra σ env
  rwa [HyperTerm.eval_toBCH, HyperTerm.eval_toBCH] at h1

/-! ## Section 5: BCI Term Gadgets in `BorrowBCI N` -/

section Gadgets

def chiTerm {r : Nat} (t : BCITerm r) : BCITerm r :=
  .mul t (.mul .zero (.mul .zero t))

def negBaseTerm {r : Nat} (t : BCITerm r) : BCITerm r :=
  .mul .zero t

def addBaseTerm {r : Nat} (t₁ t₂ : BCITerm r) : BCITerm r :=
  .mul t₁ (negBaseTerm t₂)

def mulBaseTerm {r : Nat} : Nat → BCITerm r → BCITerm r
  | 0, _ => .zero
  | c + 1, t => addBaseTerm (mulBaseTerm c t) t

def sumFinTerm {r : Nat} : (n : Nat) → (Fin n → BCITerm r) → BCITerm r
  | 0, _ => .zero
  | n + 1, f => addBaseTerm (sumFinTerm n (fun i => f i.castSucc)) (f (Fin.last n))

theorem eval_chiTerm {N r : Nat} (hN : 0 < N) (t : BCITerm r) (xs : Fin r → BorrowElem N) :
    (chiTerm t).eval (borrowBCI N hN) xs = ((t.eval (borrowBCI N hN) xs).1, ⟨0, hN⟩) := by
  unfold chiTerm
  simp only [BCITerm.eval]
  generalize t.eval (borrowBCI N hN) xs = v
  simp only [borrowBCI, borrowMul]
  have hv := v.2.isLt
  have h0 : (0 + N - (0 + N - v.2.val) % N) % N = v.2.val :=
    sub_mod_sub_cancel hN hv
  apply Prod.ext
  · simp only [h0]
    have hng : ¬ (v.2.val > v.2.val) := by omega
    simp [hng]
  · apply Fin.ext
    simp only [h0]
    exact (sub_mod_eq_zero_iff hv hv).mpr rfl

theorem eval_negBaseTerm {N r : Nat} (hN : 0 < N) (t : BCITerm r) (xs : Fin r → BorrowElem N) :
    (negBaseTerm t).eval (borrowBCI N hN) xs =
      (0, ⟨(N - (t.eval (borrowBCI N hN) xs).2.val) % N, Nat.mod_lt _ hN⟩) := by
  simp only [negBaseTerm, BCITerm.eval, borrowBCI, borrowMul, Nat.zero_sub, Nat.zero_add]

theorem eval_addBaseTerm {N r : Nat} (hN : 0 < N) (t₁ t₂ : BCITerm r) (xs : Fin r → BorrowElem N)
    (h1 : (t₁.eval (borrowBCI N hN) xs).1 = 0) :
    (addBaseTerm t₁ t₂).eval (borrowBCI N hN) xs =
      (0, ⟨((t₁.eval (borrowBCI N hN) xs).2.val + (t₂.eval (borrowBCI N hN) xs).2.val) % N,
           Nat.mod_lt _ hN⟩) := by
  unfold addBaseTerm negBaseTerm
  simp only [BCITerm.eval]
  generalize t₁.eval (borrowBCI N hN) xs = v₁ at h1 ⊢
  generalize t₂.eval (borrowBCI N hN) xs = v₂
  simp only [borrowBCI, borrowMul, h1, Nat.zero_sub, Nat.zero_add]
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp only
    have hv₁ := v₁.2.isLt
    have hv₂ := v₂.2.isLt
    by_cases hz : v₂.2.val = 0
    · simp only [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv₁]
    · have hlt : N - v₂.2.val < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have heq : v₁.2.val + N - (N - v₂.2.val) = v₁.2.val + v₂.2.val := by omega
      rw [heq]

theorem eval_mulBaseTerm {N r : Nat} (hN : 0 < N) (c : Nat) (t : BCITerm r) (xs : Fin r → BorrowElem N) :
    (mulBaseTerm c t).eval (borrowBCI N hN) xs =
      (0, ⟨(c * (t.eval (borrowBCI N hN) xs).2.val) % N, Nat.mod_lt _ hN⟩) := by
  induction c with
  | zero =>
    simp only [mulBaseTerm, BCITerm.eval, borrowBCI, Nat.zero_mul, Nat.zero_mod]
  | succ c ih =>
    unfold mulBaseTerm
    have hfst : ((mulBaseTerm c t).eval (borrowBCI N hN) xs).1 = 0 := by rw [ih]
    rw [eval_addBaseTerm hN _ _ xs hfst, ih]
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_pos {n : Nat} (f : Fin (n + 1) → Nat) (i : Fin (n + 1)) :
    f i ≤ finSum f := by
  induction n with
  | zero =>
    have : i = Fin.last 0 := Fin.ext (by omega)
    subst this
    simp [finSum]
  | succ n ih =>
    unfold finSum
    by_cases h : i.val = n + 1
    · have : i = Fin.last (n + 1) := Fin.ext h
      subst this
      omega
    · have hlt : i.val < n + 1 := by omega
      have heq : i = (⟨i.val, hlt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
      rw [heq]
      have := ih (fun j => f j.castSucc) ⟨i.val, hlt⟩
      omega

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, h (Fin.last n)]
    congr 1
    exact ih (fun i => h i.castSucc)

theorem eval_sumFinTerm {N r : Nat} (hN : 0 < N) (n : Nat) (f : Fin n → BCITerm r)
    (xs : Fin r → BorrowElem N)
    (h0 : ∀ i, ((f i).eval (borrowBCI N hN) xs).1 = 0) :
    (sumFinTerm n f).eval (borrowBCI N hN) xs =
      (0, ⟨(finSum (fun i => ((f i).eval (borrowBCI N hN) xs).2.val)) % N, Nat.mod_lt _ hN⟩) := by
  induction n with
  | zero =>
    simp only [sumFinTerm, BCITerm.eval, borrowBCI, finSum, Nat.zero_mod]
  | succ n ih =>
    unfold sumFinTerm
    have ih' := ih (fun i => f i.castSucc) (fun i => h0 i.castSucc)
    have hfst : ((sumFinTerm n (fun i => f i.castSucc)).eval (borrowBCI N hN) xs).1 = 0 := by
      rw [ih']
    rw [eval_addBaseTerm hN _ _ xs hfst, ih']
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp only [finSum]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Linear base term computing `(0, (∑ i, 2 * g(y_i)) % N)`. -/
def lin2BaseTerm (r : Nat) : BCITerm r :=
  sumFinTerm r (fun i => mulBaseTerm 2 (.var i))

theorem eval_lin2BaseTerm {N : Nat} (hN : 0 < N) (r : Nat) (xs : Fin r → BorrowElem N) :
    (lin2BaseTerm r).eval (borrowBCI N hN) xs =
      (0, ⟨(finSum (fun i => (2 * (xs i).2.val) % N)) % N, Nat.mod_lt _ hN⟩) := by
  unfold lin2BaseTerm
  have h0 : ∀ i : Fin r, ((mulBaseTerm 2 (.var i)).eval (borrowBCI N hN) xs).1 = 0 := by
    intro i; rw [eval_mulBaseTerm]
  rw [eval_sumFinTerm hN r _ xs h0]
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp only
    congr 1
    apply finSum_congr
    intro i
    rw [eval_mulBaseTerm]
    rfl

theorem finSum_mod_eq {N n : Nat} (f : Fin n → Nat) :
    (finSum (fun i => f i % N)) % N = (finSum f) % N := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [Nat.add_mod, ih (fun i => f i.castSucc), Nat.mod_mod, ← Nat.add_mod]

theorem finSum_neg_mod {N n : Nat} (a : Fin n → Nat) (ha : ∀ i, a i < N)
    (hpos : 0 < finSum (fun i => 2 * a i))
    (hsum : finSum (fun i => 2 * a i) < N) :
    (finSum (fun i => (2 * (N - a i)) % N)) % N = N - finSum (fun i => 2 * a i) := by
  have h2 : (finSum (fun i => (2 * (N - a i)) % N)) % N =
      (finSum (fun i => 2 * (N - a i))) % N := finSum_mod_eq (fun i => 2 * (N - a i))
  rw [h2]
  have htot : finSum (fun i => 2 * (N - a i)) + finSum (fun i => 2 * a i) = 2 * n * N := by
    clear hsum hpos h2
    induction n with
    | zero => simp [finSum]
    | succ n ih =>
      simp only [finSum]
      have ih' := ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
      have hlast := ha (Fin.last n)
      have : 2 * (N - a (Fin.last n)) + 2 * a (Fin.last n) = 2 * N := by omega
      have hmul : 2 * (n + 1) * N = 2 * n * N + 2 * N := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
  have hn_pos : 0 < 2 * n := by
    cases n with
    | zero => simp [finSum] at hpos
    | succ _ => omega
  have heq : finSum (fun i => 2 * (N - a i)) = (2 * n - 1) * N + (N - finSum (fun i => 2 * a i)) := by
    have : 2 * n * N = (2 * n - 1) * N + N := by
      cases h2n : 2 * n with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega
  rw [heq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]

/-- Base carrier `tauTerm r`: maps `y_0, ..., y_{r-1}` (with `g(y_i) = N - a_i`, `∑ 2 a_i < N`)
    to `(b(y_0), N - ∑ 2 a_i)`. -/
def tauTerm (N : Nat) (r : Nat) : BCITerm (r + 1) :=
  let hTerm := sumFinTerm (r + 1) (fun i =>
    if i.val = 0 then mulBaseTerm (N - 1) (.var i) else mulBaseTerm (N - 2) (.var i))
  .mul (.var ⟨0, Nat.zero_lt_succ r⟩) hTerm

theorem eval_tauTerm {N : Nat} (hN : 2 ≤ N) (r : Nat)
    (xs : Fin (r + 1) → BorrowElem N) (a : Fin (r + 1) → Nat)
    (ha_pos : ∀ i, 1 ≤ a i)
    (hg : ∀ i, (xs i).2.val = N - a i)
    (hsum : finSum (fun i => 2 * a i) < N) :
    (tauTerm N r).eval (borrowBCI N (by omega)) xs =
      ((xs ⟨0, Nat.zero_lt_succ r⟩).1,
       ⟨N - finSum (fun i => 2 * a i), by
         have hpos : 0 < finSum (fun i => 2 * a i) := by
           have := finSum_pos (fun i => 2 * a i) ⟨0, Nat.zero_lt_succ r⟩
           have := ha_pos ⟨0, Nat.zero_lt_succ r⟩
           omega
         omega⟩) := by
  have hN0 : 0 < N := by omega
  unfold tauTerm
  simp only [BCITerm.eval]
  let f : Fin (r + 1) → BCITerm (r + 1) := fun i =>
    if i.val = 0 then mulBaseTerm (N - 1) (.var i) else mulBaseTerm (N - 2) (.var i)
  have hf0 : ∀ i, ((f i).eval (borrowBCI N hN0) xs).1 = 0 := by
    intro i; simp only [f]
    split <;> rw [eval_mulBaseTerm]
  rw [eval_sumFinTerm hN0 (r + 1) f xs hf0]
  -- Compute the sum H = (finSum ...) % N = finSum (2 * a i) - a 0
  have ha_lt : ∀ i, a i < N := by
    intro i
    have := finSum_pos (fun j => 2 * a j) i
    omega
  have hH_val : (finSum (fun i => ((f i).eval (borrowBCI N hN0) xs).2.val)) % N =
      finSum (fun i => 2 * a i) - a ⟨0, Nat.zero_lt_succ r⟩ := by
    have hterm : ∀ i : Fin (r + 1),
        ((f i).eval (borrowBCI N hN0) xs).2.val =
          (if i.val = 0 then a i else 2 * a i) % N := by
      intro i
      simp only [f]
      split
      · rw [eval_mulBaseTerm]; simp only [BCITerm.eval, hg i]
        have ha1 := ha_pos i
        have hal := ha_lt i
        have h2 : (N - 1) * (N - a i) = (N - a i - 1) * N + a i := by
          have hA : (N - 1) * (N - a i) + 1 * (N - a i) = N * (N - a i) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have hB : N * (N - a i) = (N - a i) * N := Nat.mul_comm _ _
          have hC : (N - a i - 1) * N + 1 * N = (N - a i) * N := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [h2, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      · rw [eval_mulBaseTerm]; simp only [BCITerm.eval, hg i]
        have ha1 := ha_pos i
        have hal := ha_lt i
        have h2a : 2 * a i < N := by
          have := finSum_pos (fun j => 2 * a j) i
          omega
        have h2 : (N - 2) * (N - a i) = (N - a i - 2) * N + 2 * a i := by
          have hA : (N - 2) * (N - a i) + 2 * (N - a i) = N * (N - a i) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hN]
          have hB : N * (N - a i) = (N - a i) * N := Nat.mul_comm _ _
          have hC : (N - a i - 2) * N + 2 * N = (N - a i) * N := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [h2, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
    rw [finSum_congr hterm, finSum_mod_eq]
    have hsum_eq : finSum (fun i : Fin (r + 1) => if i.val = 0 then a i else 2 * a i) +
        a ⟨0, Nat.zero_lt_succ r⟩ = finSum (fun i => 2 * a i) := by
      clear hterm hf0 f hsum ha_lt ha_pos hg xs
      induction r with
      | zero =>
        simp [finSum]; omega
      | succ r ih =>
        have hstep1 : finSum (fun i : Fin (r + 2) => if i.val = 0 then a i else 2 * a i) =
            finSum (fun i : Fin (r + 1) => if i.val = 0 then a i.castSucc else 2 * a i.castSucc) +
            2 * a (Fin.last (r + 1)) := by
          change finSum (fun i : Fin (r + 1) => if i.castSucc.val = 0 then a i.castSucc else 2 * a i.castSucc) +
            (if (Fin.last (r + 1)).val = 0 then a (Fin.last (r + 1)) else 2 * a (Fin.last (r + 1))) = _
          simp only [Fin.val_castSucc, Fin.val_last]
          have hne : ¬ (r + 1 = 0) := Nat.succ_ne_zero r
          simp only [hne, ↓reduceIte]
        have hstep2 : finSum (fun i : Fin (r + 2) => 2 * a i) =
            finSum (fun i : Fin (r + 1) => 2 * a i.castSucc) + 2 * a (Fin.last (r + 1)) := rfl
        have ih' := ih (fun i => a i.castSucc)
        have h0 : a (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)).castSucc = a ⟨0, Nat.zero_lt_succ (r + 1)⟩ := rfl
        rw [hstep1, hstep2, ← h0]
        omega
    have hlt : finSum (fun i : Fin (r + 1) => if i.val = 0 then a i else 2 * a i) < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  have ha0_le : a ⟨0, Nat.zero_lt_succ r⟩ ≤ finSum (fun i => 2 * a i) := by
    have := finSum_pos (fun i => 2 * a i) ⟨0, Nat.zero_lt_succ r⟩
    omega
  have hnb : ¬ (finSum (fun i => 2 * a i) - a ⟨0, Nat.zero_lt_succ r⟩ >
      N - a ⟨0, Nat.zero_lt_succ r⟩) := by omega
  have hH_fin : (⟨(finSum (fun i => ((f i).eval (borrowBCI N hN0) xs).2.val)) % N, Nat.mod_lt _ hN0⟩ : Fin N) =
      ⟨finSum (fun i => 2 * a i) - a ⟨0, Nat.zero_lt_succ r⟩, by omega⟩ := Fin.ext hH_val
  rw [hH_fin]
  simp only [borrowBCI, borrowMul, hg ⟨0, Nat.zero_lt_succ r⟩]
  apply Prod.ext
  · simp only [hnb, ↓reduceIte, Nat.sub_zero]
  · apply Fin.ext
    simp only
    have hsub : N - a ⟨0, Nat.zero_lt_succ r⟩ + N -
        (finSum (fun i => 2 * a i) - a ⟨0, Nat.zero_lt_succ r⟩) =
        (N - finSum (fun i => 2 * a i)) + N := by omega
    rw [hsub, Nat.add_mod_right]
    have hpos : 0 < finSum (fun i => 2 * a i) := by
      have := finSum_pos (fun i => 2 * a i) ⟨0, Nat.zero_lt_succ r⟩
      have := ha_pos ⟨0, Nat.zero_lt_succ r⟩
      omega
    exact Nat.mod_eq_of_lt (by omega)

/-- `oneTerm c y = chi(y) * chi(y * mulBase c y)`.
    When `b(y) ≥ 1`, `g(y) = N - a'`, and `(c * a) % N = 1`, this evaluates to
    `(1, 0)` if `a ∣ a'` and `(0, 0)` otherwise! -/
def oneTerm {r : Nat} (c : Nat) (y : BCITerm r) : BCITerm r :=
  .mul (chiTerm y) (chiTerm (.mul y (mulBaseTerm c y)))

theorem eval_oneTerm {N M a a' c r : Nat}
    (hpM : M * M < N) (ha2 : 2 ≤ a) (haM : a ≤ M)
    (ha'2 : 2 ≤ a') (ha'M : a' ≤ M) (hca : (c * a) % N = 1)
    (y : BCITerm r) (xs : Fin r → BorrowElem N)
    (hb : 1 ≤ (y.eval (borrowBCI N (by have := Nat.le_mul_self M; omega)) xs).1)
    (hg : (y.eval (borrowBCI N (by have := Nat.le_mul_self M; omega)) xs).2.val = N - a') :
    (oneTerm c y).eval (borrowBCI N (by have := Nat.le_mul_self M; omega)) xs =
      (if a ∣ a' then 1 else 0, ⟨0, by have := Nat.le_mul_self M; omega⟩) := by
  have hN0 : 0 < N := by have := Nat.le_mul_self M; omega
  unfold oneTerm
  simp only [BCITerm.eval]
  rw [eval_chiTerm hN0, eval_chiTerm hN0]
  simp only [BCITerm.eval, eval_mulBaseTerm]
  generalize y.eval (borrowBCI N hN0) xs = v at hb hg ⊢
  simp only [borrowBCI, borrowMul, hg]
  have hsep := prime_sep_lemma hpM ha2 haM ha'2 ha'M hca
  apply Prod.ext
  · simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
    by_cases hdvd : a ∣ a'
    · have hgt : N - a' < (c * (N - a')) % N := hsep.mpr hdvd
      simp only [hdvd, hgt, ↓reduceIte]
      omega
    · have hngt : ¬ (N - a' < (c * (N - a')) % N) := fun h => hdvd (hsep.mp h)
      simp only [hdvd, hngt, ↓reduceIte]
      omega
  · apply Fin.ext
    simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self]

/-- Subtracting a list of `B(0)` terms sequentially. -/
def subListTerm {r : Nat} (base : BCITerm r) : List (BCITerm r) → BCITerm r
  | [] => base
  | t :: ts => subListTerm (.mul base t) ts

theorem eval_subListTerm_b0 {N r : Nat} (hN : 0 < N)
    (base : BCITerm r) (ts : List (BCITerm r)) (xs : Fin r → BorrowElem N)
    (hb : (base.eval (borrowBCI N hN) xs).2.val = 0)
    (hts : ∀ t ∈ ts, (t.eval (borrowBCI N hN) xs).2.val = 0) :
    ((subListTerm base ts).eval (borrowBCI N hN) xs).2.val = 0 ∧
    (∀ b0, (base.eval (borrowBCI N hN) xs).1 = b0 →
      (∀ t ∈ ts, (t.eval (borrowBCI N hN) xs).1 = 0) →
      ((subListTerm base ts).eval (borrowBCI N hN) xs).1 = b0) ∧
    ((base.eval (borrowBCI N hN) xs).1 ≤ 1 →
      (∃ t ∈ ts, 1 ≤ (t.eval (borrowBCI N hN) xs).1) →
      ((subListTerm base ts).eval (borrowBCI N hN) xs).1 = 0) := by
  induction ts generalizing base with
  | nil =>
    refine ⟨hb, fun b0 hb0 _ => hb0, fun _ ⟨_, hm, _⟩ => nomatch hm⟩
  | cons t ts ih =>
    have ht0 : (t.eval (borrowBCI N hN) xs).2.val = 0 := hts t (List.Mem.head _)
    have hts' : ∀ u ∈ ts, (u.eval (borrowBCI N hN) xs).2.val = 0 :=
      fun u hu => hts u (List.Mem.tail _ hu)
    have hmul_snd : ((BCITerm.mul base t).eval (borrowBCI N hN) xs).2.val = 0 := by
      simp only [BCITerm.eval]
      generalize base.eval (borrowBCI N hN) xs = vb at hb
      generalize t.eval (borrowBCI N hN) xs = vt at ht0
      simp [borrowBCI, borrowMul, hb, ht0]
    have hmul_fst : ((BCITerm.mul base t).eval (borrowBCI N hN) xs).1 =
        (base.eval (borrowBCI N hN) xs).1 - (t.eval (borrowBCI N hN) xs).1 := by
      simp only [BCITerm.eval]
      generalize base.eval (borrowBCI N hN) xs = vb at hb
      generalize t.eval (borrowBCI N hN) xs = vt at ht0
      simp [borrowBCI, borrowMul, hb, ht0]
    obtain ⟨hsnd, hkeep, hkill⟩ := ih (.mul base t) hmul_snd hts'
    refine ⟨hsnd, ?_, ?_⟩
    · intro b0 hb0 hall
      apply hkeep b0
      · rw [hmul_fst, hb0, hall t (List.Mem.head _), Nat.sub_zero]
      · intro u hu; exact hall u (List.Mem.tail _ hu)
    · intro hle1 ⟨u, hu, hu1⟩
      cases hu with
      | head =>
        have hzero : ((BCITerm.mul base t).eval (borrowBCI N hN) xs).1 = 0 := by
          rw [hmul_fst]; omega
        -- Once 0, stays 0!
        exact (by
          clear hkill hkeep
          have hstay : ∀ (l : List (BCITerm r)) (b : BCITerm r),
              (b.eval (borrowBCI N hN) xs).1 = 0 →
              (b.eval (borrowBCI N hN) xs).2.val = 0 →
              (∀ w ∈ l, (w.eval (borrowBCI N hN) xs).2.val = 0) →
              ((subListTerm b l).eval (borrowBCI N hN) xs).1 = 0 := by
            intro l
            induction l with
            | nil => intro b hb1 _ _; exact hb1
            | cons w ws ihw =>
              intro b hb1 hb2 hws
              apply ihw (.mul b w)
              · simp only [BCITerm.eval]
                generalize b.eval (borrowBCI N hN) xs = vb at hb1
                simp [borrowBCI, borrowMul, hb1]
              · simp only [BCITerm.eval]
                have hw0 := hws w (List.Mem.head _)
                generalize b.eval (borrowBCI N hN) xs = vb at hb2
                generalize w.eval (borrowBCI N hN) xs = vw at hw0
                simp [borrowBCI, borrowMul, hb2, hw0]
              · intro z hz; exact hws z (List.Mem.tail _ hz)
          exact hstay ts (.mul base t) hzero hmul_snd hts')
      | tail _ hu' =>
        exact hkill (by rw [hmul_fst]; omega) ⟨u, hu', hu1⟩

/-- Exact point indicator `deltaTerm`: given a prime `N > M * M` and `2 ≤ a ≤ M`,
    there exists a BCI term `d` (depending only on `N, M, a`) such that for every
    `2 ≤ a' ≤ M` and `1 ≤ b`, `d(b, N - a') = (if a' = a then 1 else 0, 0)`. -/
theorem exists_deltaTerm {N M a : Nat}
    (hp : IsPrime N) (hpM : M * M < N) (ha2 : 2 ≤ a) (haM : a ≤ M)
    {r : Nat} (y : BCITerm r) :
    ∃ d : BCITerm r, ∀ (xs : Fin r → BorrowElem N) (a' : Nat),
      2 ≤ a' → a' ≤ M →
      1 ≤ (y.eval (borrowBCI N (by have := Nat.le_mul_self M; omega)) xs).1 →
      (y.eval (borrowBCI N (by have := Nat.le_mul_self M; omega)) xs).2.val = N - a' →
      d.eval (borrowBCI N (by have := Nat.le_mul_self M; omega)) xs =
        (if a' = a then 1 else 0, ⟨0, by have := Nat.le_mul_self M; omega⟩) := by
  have hN0 : 0 < N := by have := Nat.le_mul_self M; omega
  have hMltN : M < N := by have := Nat.le_mul_self M; omega
  -- Helper: build list of oneTerm c_k y for all k in [lo, hi] with a ∣ k and a < k
  have build_list : ∀ k : Nat, k ≤ M →
      ∃ ts : List (BCITerm r),
        (∀ t ∈ ts, ∀ xs a', 2 ≤ a' → a' ≤ M →
          1 ≤ (y.eval (borrowBCI N hN0) xs).1 →
          (y.eval (borrowBCI N hN0) xs).2.val = N - a' →
          (t.eval (borrowBCI N hN0) xs).2.val = 0) ∧
        (∀ xs a', 2 ≤ a' → a' ≤ M →
          1 ≤ (y.eval (borrowBCI N hN0) xs).1 →
          (y.eval (borrowBCI N hN0) xs).2.val = N - a' →
          ((∀ t ∈ ts, (t.eval (borrowBCI N hN0) xs).1 = 0) ↔
            ∀ m, a < m → m ≤ k → a ∣ m → ¬ (m ∣ a'))) ∧
        (∀ xs a', 2 ≤ a' → a' ≤ M →
          1 ≤ (y.eval (borrowBCI N hN0) xs).1 →
          (y.eval (borrowBCI N hN0) xs).2.val = N - a' →
          ((∃ t ∈ ts, 1 ≤ (t.eval (borrowBCI N hN0) xs).1) ↔
            ∃ m, a < m ∧ m ≤ k ∧ a ∣ m ∧ m ∣ a')) := by
    intro k hkM
    induction k with
    | zero =>
      refine ⟨[], (fun _ h => by cases h), ?_, ?_⟩
      · intro xs a' _ _ _ _; constructor
        · intro _ m hm1 hm2; omega
        · intro _ _ h; cases h
      · intro xs a' _ _ _ _; constructor
        · rintro ⟨_, h, _⟩; cases h
        · rintro ⟨m, hm1, hm2, _, _⟩; omega
    | succ k ih =>
      obtain ⟨ts, hts0, hts_all, hts_ex⟩ := ih (by omega)
      by_cases hcond : a < k + 1 ∧ a ∣ k + 1
      · obtain ⟨c, _, hck⟩ := exists_mod_inv hp (by omega : 0 < k + 1) (by omega : k + 1 < N)
        let tnew := oneTerm c y
        refine ⟨tnew :: ts, ?_, ?_, ?_⟩
        · intro t ht xs a' ha'2 ha'M hb hg
          cases ht with
          | head =>
            have h1 := eval_oneTerm hpM (by omega : 2 ≤ k + 1) hkM ha'2 ha'M hck y xs hb hg
            change ((oneTerm c y).eval (borrowBCI N hN0) xs).2.val = 0
            rw [h1]
          | tail _ ht' => exact hts0 t ht' xs a' ha'2 ha'M hb hg
        · intro xs a' ha'2 ha'M hb hg
          have htnew := eval_oneTerm hpM (by omega) hkM ha'2 ha'M hck y xs hb hg
          constructor
          · intro hall m hm1 hm2 ham hma'
            by_cases hmk : m = k + 1
            · subst hmk
              have h0 := hall tnew (List.Mem.head _)
              rw [htnew] at h0
              simp [hma'] at h0
            · exact (hts_all xs a' ha'2 ha'M hb hg).mp
                (fun t ht => hall t (List.Mem.tail _ ht)) m hm1 (by omega) ham hma'
          · intro hno t ht
            cases ht with
            | head =>
              rw [htnew]
              have : ¬ (k + 1 ∣ a') := hno (k + 1) hcond.1 (Nat.le_refl _) hcond.2
              simp [this]
            | tail _ ht' =>
              exact (hts_all xs a' ha'2 ha'M hb hg).mpr
                (fun m hm1 hm2 ham => hno m hm1 (by omega) ham) t ht'
        · intro xs a' ha'2 ha'M hb hg
          have htnew := eval_oneTerm hpM (by omega) hkM ha'2 ha'M hck y xs hb hg
          constructor
          · rintro ⟨t, ht, ht1⟩
            cases ht with
            | head =>
              rw [htnew] at ht1
              by_cases hd : k + 1 ∣ a'
              · exact ⟨k + 1, hcond.1, Nat.le_refl _, hcond.2, hd⟩
              · simp [hd] at ht1
            | tail _ ht' =>
              obtain ⟨m, hm1, hm2, ham, hma'⟩ :=
                (hts_ex xs a' ha'2 ha'M hb hg).mp ⟨t, ht', ht1⟩
              exact ⟨m, hm1, by omega, ham, hma'⟩
          · rintro ⟨m, hm1, hm2, ham, hma'⟩
            by_cases hmk : m = k + 1
            · subst hmk
              refine ⟨tnew, List.Mem.head _, ?_⟩
              rw [htnew]; simp [hma']
            · obtain ⟨t, ht', ht1⟩ :=
                (hts_ex xs a' ha'2 ha'M hb hg).mpr ⟨m, hm1, by omega, ham, hma'⟩
              exact ⟨t, List.Mem.tail _ ht', ht1⟩
      · refine ⟨ts, hts0, ?_, ?_⟩
        · intro xs a' ha'2 ha'M hb hg
          rw [hts_all xs a' ha'2 ha'M hb hg]
          constructor
          · intro h m hm1 hm2 ham
            by_cases hmk : m = k + 1
            · subst hmk; exfalso; exact hcond ⟨hm1, ham⟩
            · exact h m hm1 (by omega) ham
          · intro h m hm1 hm2 ham
            exact h m hm1 (by omega) ham
        · intro xs a' ha'2 ha'M hb hg
          rw [hts_ex xs a' ha'2 ha'M hb hg]
          constructor
          · rintro ⟨m, hm1, hm2, ham, hma'⟩
            exact ⟨m, hm1, by omega, ham, hma'⟩
          · rintro ⟨m, hm1, hm2, ham, hma'⟩
            by_cases hmk : m = k + 1
            · subst hmk; exfalso; exact hcond ⟨hm1, ham⟩
            · exact ⟨m, hm1, by omega, ham, hma'⟩
  obtain ⟨ca, _, hca⟩ := exists_mod_inv hp (by omega : 0 < a) (by omega : a < N)
  obtain ⟨ts, hts0, hts_all, hts_ex⟩ := build_list M (Nat.le_refl M)
  refine ⟨subListTerm (oneTerm ca y) ts, ?_⟩
  intro xs a' ha'2 ha'M hb hg
  have hbase := eval_oneTerm hpM ha2 haM ha'2 ha'M hca y xs hb hg
  have hbase0 : ((oneTerm ca y).eval (borrowBCI N hN0) xs).2.val = 0 := by rw [hbase]
  obtain ⟨hsnd, hkeep, hkill⟩ :=
    eval_subListTerm_b0 hN0 (oneTerm ca y) ts xs hbase0
      (fun t ht => hts0 t ht xs a' ha'2 ha'M hb hg)
  apply Prod.ext
  · by_cases heq : a' = a
    · rw [heq] at hbase ha'2 ha'M hg ⊢
      simp only [↓reduceIte]
      apply hkeep 1
      · rw [hbase]; simp [Nat.dvd_refl]
      · exact (hts_all xs a ha'2 ha'M hb hg).mpr (fun m hm1 _ _ hma => by
          have := Nat.le_of_dvd (by omega) hma; omega)
    · simp only [heq, ↓reduceIte]
      by_cases hdvd : a ∣ a'
      · apply hkill
        · rw [hbase]; simp [hdvd]
        · exact (hts_ex xs a' ha'2 ha'M hb hg).mpr
            ⟨a', by have := Nat.le_of_dvd (by omega) hdvd; omega, ha'M, hdvd, Nat.dvd_refl a'⟩
      · -- base is already 0, stays 0!
        have hbase_zero : ((oneTerm ca y).eval (borrowBCI N hN0) xs).1 = 0 := by
          rw [hbase]; simp [hdvd]
        have hstay : ∀ (l : List (BCITerm r)) (b : BCITerm r),
            (b.eval (borrowBCI N hN0) xs).1 = 0 →
            (b.eval (borrowBCI N hN0) xs).2.val = 0 →
            (∀ w ∈ l, (w.eval (borrowBCI N hN0) xs).2.val = 0) →
            ((subListTerm b l).eval (borrowBCI N hN0) xs).1 = 0 := by
          intro l
          induction l with
          | nil => intro b hb1 _ _; exact hb1
          | cons w ws ihw =>
            intro b hb1 hb2 hws
            apply ihw (.mul b w)
            · simp only [BCITerm.eval]
              generalize b.eval (borrowBCI N hN0) xs = vb at hb1
              simp [borrowBCI, borrowMul, hb1]
            · simp only [BCITerm.eval]
              have hw0 := hws w (List.Mem.head _)
              generalize b.eval (borrowBCI N hN0) xs = vb at hb2
              generalize w.eval (borrowBCI N hN0) xs = vw at hw0
              simp [borrowBCI, borrowMul, hb2, hw0]
            · intro z hz; exact hws z (List.Mem.tail _ hz)
        exact hstay ts (oneTerm ca y) hbase_zero hbase0
          (fun t ht => hts0 t ht xs a' ha'2 ha'M hb hg)
  · exact Fin.ext hsnd

/-- Boolean AND on `{(0, 0), (1, 0)} ⊆ B(0)`. -/
def b0AndTerm {r : Nat} (p q : BCITerm r) : BCITerm r :=
  .mul p (.mul p q)

theorem eval_b0AndTerm {N r : Nat} (hN : 0 < N) (p q : BCITerm r)
    (xs : Fin r → BorrowElem N) (bp bq : Bool)
    (hp : p.eval (borrowBCI N hN) xs = (if bp then 1 else 0, ⟨0, hN⟩))
    (hq : q.eval (borrowBCI N hN) xs = (if bq then 1 else 0, ⟨0, hN⟩)) :
    (b0AndTerm p q).eval (borrowBCI N hN) xs = (if bp && bq then 1 else 0, ⟨0, hN⟩) := by
  unfold b0AndTerm
  simp only [BCITerm.eval]
  rw [hp, hq]
  simp only [borrowBCI, borrowMul]
  cases bp <;> cases bq <;>
    exact Prod.ext
      (by simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                     Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.lt_irrefl])
      (Fin.ext (by simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self]))

/-- Exact tuple indicator `DeltaTuple` for a target vector `atup : Fin (r + 1) → Nat`. -/
theorem exists_DeltaTuple {N M r : Nat}
    (hp : IsPrime N) (hpM : M * M < N)
    (atup : Fin (r + 1) → Nat) (ha2 : ∀ i, 2 ≤ atup i) (haM : ∀ i, atup i ≤ M) :
    ∃ D : BCITerm (r + 1), ∀ (xs : Fin (r + 1) → BorrowElem N) (a' : Fin (r + 1) → Nat),
      (∀ i, 2 ≤ a' i) → (∀ i, a' i ≤ M) →
      (∀ i, 1 ≤ (xs i).1) →
      (∀ i, (xs i).2.val = N - a' i) →
      D.eval (borrowBCI N (by have := Nat.le_mul_self M; omega)) xs =
        (if (∀ i, a' i = atup i) then 1 else 0, ⟨0, by have := Nat.le_mul_self M; omega⟩) := by
  have hN0 : 0 < N := by have := Nat.le_mul_self M; omega
  have aux2 : ∀ k' (hk : k' < r + 1),
      ∃ D : BCITerm (r + 1), ∀ (xs : Fin (r + 1) → BorrowElem N) (a' : Fin (r + 1) → Nat),
        (∀ i, 2 ≤ a' i) → (∀ i, a' i ≤ M) →
        (∀ i, 1 ≤ (xs i).1) →
        (∀ i, (xs i).2.val = N - a' i) →
        D.eval (borrowBCI N hN0) xs =
          (if (∀ i : Fin (r + 1), i.val ≤ k' → a' i = atup i) then 1 else 0, ⟨0, hN0⟩) := by
    intro k' hk
    induction k' with
    | zero =>
      obtain ⟨d0, hd0⟩ := exists_deltaTerm hp hpM (ha2 ⟨0, hk⟩) (haM ⟨0, hk⟩) (.var ⟨0, hk⟩)
      refine ⟨d0, fun xs a' ha'2 ha'M hb hg => ?_⟩
      rw [hd0 xs (a' ⟨0, hk⟩) (ha'2 ⟨0, hk⟩) (ha'M ⟨0, hk⟩) (hb ⟨0, hk⟩) (hg ⟨0, hk⟩)]
      refine Prod.ext ?_ (Fin.ext rfl)
      split <;> split
      · rfl
      · next h0 hnall =>
        exfalso; apply hnall; intro i hi
        have : i = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
        rw [this]; exact h0
      · next hn0 hall => exact absurd (hall ⟨0, hk⟩ (Nat.le_refl 0)) hn0
      · rfl
    | succ k' ih =>
      obtain ⟨Dprev, hDprev⟩ := ih (by omega)
      obtain ⟨dk, hdk⟩ := exists_deltaTerm hp hpM (ha2 ⟨k' + 1, hk⟩) (haM ⟨k' + 1, hk⟩) (.var ⟨k' + 1, hk⟩)
      refine ⟨b0AndTerm Dprev dk, fun xs a' ha'2 ha'M hb hg => ?_⟩
      have h1 := hDprev xs a' ha'2 ha'M hb hg
      have h2 := hdk xs (a' ⟨k' + 1, hk⟩) (ha'2 ⟨k' + 1, hk⟩) (ha'M ⟨k' + 1, hk⟩)
        (hb ⟨k' + 1, hk⟩) (hg ⟨k' + 1, hk⟩)
      let bp := decide (∀ i : Fin (r + 1), i.val ≤ k' → a' i = atup i)
      let bq := decide (a' ⟨k' + 1, hk⟩ = atup ⟨k' + 1, hk⟩)
      have hp' : Dprev.eval (borrowBCI N hN0) xs = (if bp then 1 else 0, ⟨0, hN0⟩) := by
        rw [h1]; simp [bp]
      have hq' : dk.eval (borrowBCI N hN0) xs = (if bq then 1 else 0, ⟨0, hN0⟩) := by
        rw [h2]; simp [bq]
      rw [eval_b0AndTerm hN0 Dprev dk xs bp bq hp' hq']
      refine Prod.ext ?_ (Fin.ext rfl)
      have hiff : (bp && bq) = true ↔ ∀ i : Fin (r + 1), i.val ≤ k' + 1 → a' i = atup i := by
        simp only [bp, bq, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hA, hB⟩ i hi
          by_cases he : i.val = k' + 1
          · have : i = ⟨k' + 1, hk⟩ := Fin.ext he
            rw [this]; exact hB
          · exact hA i (by omega)
        · intro h
          exact ⟨fun i hi => h i (by omega), h ⟨k' + 1, hk⟩ (Nat.le_refl _)⟩
      split <;> split
      · rfl
      · next ht hn => exact absurd (hiff.mp ht) hn
      · next hnt h => exact absurd (hiff.mpr h) hnt
      · rfl
  obtain ⟨D, hD⟩ := aux2 r (Nat.lt_succ_self r)
  refine ⟨D, fun xs a' ha'2 ha'M hb hg => ?_⟩
  rw [hD xs a' ha'2 ha'M hb hg]
  refine Prod.ext ?_ (Fin.ext rfl)
  have hiff : (∀ i : Fin (r + 1), i.val ≤ r → a' i = atup i) ↔ (∀ i : Fin (r + 1), a' i = atup i) :=
    ⟨fun h i => h i (by omega), fun h i _ => h i⟩
  split <;> split
  · rfl
  · next h1 hn2 => exact absurd (hiff.mp h1) hn2
  · next hn1 h2 => exact absurd (hiff.mpr h2) hn1
  · rfl

/-- Subtracting `d` from `cur` exactly `k` times. -/
def subRepeatTerm {r : Nat} (cur d : BCITerm r) : Nat → BCITerm r
  | 0 => cur
  | k + 1 => .mul (subRepeatTerm cur d k) d

theorem eval_subRepeatTerm_b0 {N r : Nat} (hN : 0 < N)
    (cur d : BCITerm r) (k : Nat) (xs : Fin r → BorrowElem N)
    (hc : (cur.eval (borrowBCI N hN) xs).2.val = 0)
    (hd : (d.eval (borrowBCI N hN) xs).2.val = 0) :
    (subRepeatTerm cur d k).eval (borrowBCI N hN) xs =
      ((cur.eval (borrowBCI N hN) xs).1 - k * (d.eval (borrowBCI N hN) xs).1, ⟨0, hN⟩) := by
  induction k with
  | zero =>
    simp only [subRepeatTerm, Nat.zero_mul, Nat.sub_zero]
    exact Prod.ext rfl (Fin.ext hc)
  | succ k ih =>
    simp only [subRepeatTerm, BCITerm.eval, ih]
    generalize cur.eval (borrowBCI N hN) xs = vc at hc ⊢
    generalize d.eval (borrowBCI N hN) xs = vd at hd ⊢
    simp only [borrowBCI, borrowMul, hd]
    apply Prod.ext
    · simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
      rw [Nat.sub_sub, ← Nat.succ_mul]
    · apply Fin.ext
      simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self]

/-- Exact threshold test `gtTerm`: given `d` evaluating to `(1, 0)` on `a_i` (else `(0, 0)`),
    `gtTerm y d b_min` evaluates to `(1, 0)` iff `d = (1, 0)` AND `b(y) > b_min`, else `(0, 0)`. -/
def gtTerm {r : Nat} (y d : BCITerm r) (b_min : Nat) : BCITerm r :=
  .mul d (.mul d (subRepeatTerm (chiTerm y) d b_min))

theorem eval_gtTerm {N r : Nat} (hN : 0 < N) (y d : BCITerm r) (b_min : Nat)
    (xs : Fin r → BorrowElem N) (bd : Bool)
    (hd : d.eval (borrowBCI N hN) xs = (if bd then 1 else 0, ⟨0, hN⟩)) :
    (gtTerm y d b_min).eval (borrowBCI N hN) xs =
      (if bd && decide (b_min < (y.eval (borrowBCI N hN) xs).1) then 1 else 0, ⟨0, hN⟩) := by
  unfold gtTerm
  simp only [BCITerm.eval]
  have hchi : ((chiTerm y).eval (borrowBCI N hN) xs).2.val = 0 := by rw [eval_chiTerm]
  have hd0 : (d.eval (borrowBCI N hN) xs).2.val = 0 := by rw [hd]
  rw [eval_subRepeatTerm_b0 hN (chiTerm y) d b_min xs hchi hd0, eval_chiTerm hN, hd]
  generalize y.eval (borrowBCI N hN) xs = vy
  simp only [borrowBCI, borrowMul]
  cases bd with
  | false =>
    apply Prod.ext
    · simp
    · apply Fin.ext; simp
  | true =>
    simp only [↓reduceIte, Nat.mul_one, Nat.zero_add, Nat.sub_zero, Nat.mod_self,
               Nat.lt_irrefl, Bool.true_and]
    apply Prod.ext
    · by_cases hlt : b_min < vy.1
      · simp only [hlt, decide_true, ↓reduceIte]; omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · apply Fin.ext
      rfl

end Gadgets

/-! ## Section 6: Weight Function and Complete Separation Theorem -/

def weight {arity : Nat → Nat} : HyperTerm arity → Nat
  | .var _ => 2
  | .app _ args => finSum (fun i => 2 * weight (args i))

theorem weight_ge_two {arity : Nat → Nat} (w : HyperTerm arity) : 2 ≤ weight w := by
  cases w with
  | var _ => exact Nat.le_refl 2
  | app f args =>
    unfold weight
    have h0 := finSum_pos (fun i => 2 * weight (args i)) ⟨0, Nat.zero_lt_succ (arity f)⟩
    have h1 := weight_ge_two (args ⟨0, Nat.zero_lt_succ (arity f)⟩)
    omega

theorem weight_app_ge_four {arity : Nat → Nat} (f : Nat)
    (args : Fin (arity f + 1) → HyperTerm arity) :
    4 ≤ weight (.app f args) := by
  unfold weight
  have h0 := finSum_pos (fun i => 2 * weight (args i)) ⟨0, Nat.zero_lt_succ (arity f)⟩
  have h1 := weight_ge_two (args ⟨0, Nat.zero_lt_succ (arity f)⟩)
  omega

theorem weight_child_lt {arity : Nat → Nat} (f : Nat)
    (args : Fin (arity f + 1) → HyperTerm arity) (i : Fin (arity f + 1)) :
    weight (args i) < weight (.app f args) := by
  change weight (args i) < finSum (fun j => 2 * weight (args j))
  have h0 := finSum_pos (fun j => 2 * weight (args j)) i
  have h1 := weight_ge_two (args i)
  omega

/-- Case 1: If `weight w₁ ≠ weight w₂`, linear base terms in `BorrowBCI N` separate `w₁` and `w₂`. -/
theorem separate_diff_weight {arity : Nat → Nat} (w₁ w₂ : HyperTerm arity)
    (hne : weight w₁ ≠ weight w₂) :
    ¬ IsTermalHyperidentityBCI arity w₁ w₂ := by
  intro hth
  let M := max (weight w₁) (weight w₂)
  let N := M + 1
  have hN0 : 0 < N := Nat.succ_pos M
  let σ : ∀ f, BCITerm (arity f + 1) := fun f => lin2BaseTerm (arity f + 1)
  let env : Nat → BorrowElem N := fun _ => (0, ⟨N - 2, by
    have : 2 ≤ M := Nat.le_trans (weight_ge_two w₁) (Nat.le_max_left _ _)
    omega⟩)
  have heval : ∀ w : HyperTerm arity, weight w ≤ M →
      w.eval (borrowBCI N hN0) σ env = (0, ⟨N - weight w, by
        have := weight_ge_two w; omega⟩) := by
    intro w hwM
    induction w with
    | var k => rfl
    | app f args ih =>
      simp only [HyperTerm.eval, σ]
      rw [eval_lin2BaseTerm hN0]
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simp only
        have hch : ∀ i : Fin (arity f + 1),
            ((args i).eval (borrowBCI N hN0) σ env).2.val = N - weight (args i) := by
          intro i
          have hlt := weight_child_lt f args i
          rw [ih i (by omega)]
        have hcongr : (finSum (fun i => (2 * ((args i).eval (borrowBCI N hN0) σ env).2.val) % N)) % N =
            (finSum (fun i => (2 * (N - weight (args i))) % N)) % N := by
          congr 1; exact finSum_congr (fun i => by rw [hch i])
        rw [hcongr]
        exact finSum_neg_mod (fun i => weight (args i))
          (fun i => by have := weight_child_lt f args i; omega)
          (by change 0 < weight (.app f args); have := weight_ge_two (.app f args); omega)
          (by change weight (.app f args) < N; omega)
  have h1 := heval w₁ (Nat.le_max_left _ _)
  have h2 := heval w₂ (Nat.le_max_right _ _)
  have heq := hth (BorrowElem N) (borrowBCI N hN0) σ env
  rw [h1, h2] at heq
  have hsnd : N - weight w₁ = N - weight w₂ := congrArg (fun p => p.2.val) heq
  have hw1 : weight w₁ ≤ M := Nat.le_max_left _ _
  have hw2 : weight w₂ ≤ M := Nat.le_max_right _ _
  omega

/-- Inductive invariant for Case 2:
    `σ` is a valid substitution at level `k ≤ M` if:
    - For every `f` and every valid input `xs` (with `g(xs i) = N - a' i`, `2 ≤ a' i`, `1 ≤ b(xs i)`,
      and `sum = finSum (2 * a') ≤ M`), `σ f` evaluates to `(b_out, N - sum)` where:
      - `b_out ≤ (xs 0).1`,
      - `(xs 0).1 - 1 ≤ b_out` if `sum ≤ k`, and
      - `b_out = (xs 0).1` if `k < sum`. -/
private def ValidSub {arity : Nat → Nat} {N M : Nat} (hN : 0 < N)
    (k : Nat) (σ : ∀ f, BCITerm (arity f + 1)) : Prop :=
  ∀ (f : Nat) (xs : Fin (arity f + 1) → BorrowElem N) (a' : Fin (arity f + 1) → Nat),
    (∀ i, 2 ≤ a' i) →
    (∀ i, 1 ≤ (xs i).1) →
    (∀ i, (xs i).2.val = N - a' i) →
    finSum (fun i => 2 * a' i) ≤ M →
    let res := (σ f).eval (borrowBCI N hN) xs
    res.2.val = N - finSum (fun i => 2 * a' i) ∧
    (xs ⟨0, Nat.zero_lt_succ (arity f)⟩).1 - (if finSum (fun i => 2 * a' i) ≤ k then 1 else 0) ≤ res.1 ∧
    (k < finSum (fun i => 2 * a' i) → res.1 = (xs ⟨0, Nat.zero_lt_succ (arity f)⟩).1)

private theorem validSub_eval {arity : Nat → Nat} {N M k : Nat} (hN : 0 < N)
    (σ : ∀ f, BCITerm (arity f + 1)) (env : Nat → BorrowElem N)
    (hvalid : ValidSub (M := M) hN k σ)
    (henv_g : ∀ x, (env x).2.val = N - 2)
    (henv_b : ∀ x, M + 1 ≤ (env x).1) :
    ∀ w : HyperTerm arity, weight w ≤ M →
      (w.eval (borrowBCI N hN) σ env).2.val = N - weight w ∧
      M + 3 - weight w ≤ (w.eval (borrowBCI N hN) σ env).1 := by
  intro w hwM
  induction w with
  | var x =>
    refine ⟨henv_g x, ?_⟩
    have := henv_b x
    simp [HyperTerm.eval, weight]
    omega
  | app f args ih =>
    have hch : ∀ i, (args i).eval (borrowBCI N hN) σ env |>.2.val = N - weight (args i) ∧
        M + 3 - weight (args i) ≤ ((args i).eval (borrowBCI N hN) σ env).1 :=
      fun i => ih i (Nat.le_trans (Nat.le_of_lt (weight_child_lt f args i)) hwM)
    have hres := hvalid f (fun i => (args i).eval (borrowBCI N hN) σ env)
      (fun i => weight (args i))
      (fun i => weight_ge_two (args i))
      (fun i => by
        have h1 := (hch i).2
        have h2 := weight_child_lt f args i
        omega)
      (fun i => (hch i).1)
      hwM
    refine ⟨hres.1, ?_⟩
    simp only [HyperTerm.eval]
    have h0 := (hch ⟨0, Nat.zero_lt_succ (arity f)⟩).2
    have hlt := weight_child_lt f args ⟨0, Nat.zero_lt_succ (arity f)⟩
    have hlow := hres.2.1
    have hi : (if finSum (fun i => 2 * weight (args i)) ≤ k then 1 else 0) ≤ 1 := by
      split <;> omega
    omega

/-- Adding a penalty term `pen` that only fires at `finSum (2 * a') = k` preserves
    evaluation on ALL hyperterms of weight `< k`! -/
private theorem eval_unchanged_below {arity : Nat → Nat} {N M k : Nat} (hN : 0 < N)
    (σ₁ σ₂ : ∀ f, BCITerm (arity f + 1)) (env : Nat → BorrowElem N)
    (hvalid₁ : ValidSub (M := M) hN (k - 1) σ₁)
    (henv_g : ∀ x, (env x).2.val = N - 2)
    (henv_b : ∀ x, M + 1 ≤ (env x).1)
    (hagree : ∀ (f : Nat) (xs : Fin (arity f + 1) → BorrowElem N) (a' : Fin (arity f + 1) → Nat),
      (∀ i, 2 ≤ a' i) → (∀ i, 1 ≤ (xs i).1) → (∀ i, (xs i).2.val = N - a' i) →
      finSum (fun i => 2 * a' i) < k →
      (σ₂ f).eval (borrowBCI N hN) xs = (σ₁ f).eval (borrowBCI N hN) xs) :
    ∀ w : HyperTerm arity, weight w < k → weight w ≤ M →
      w.eval (borrowBCI N hN) σ₂ env = w.eval (borrowBCI N hN) σ₁ env := by
  intro w hwk hwM
  induction w with
  | var x => rfl
  | app f args ih =>
    simp only [HyperTerm.eval]
    have hch_eq : (fun i => (args i).eval (borrowBCI N hN) σ₂ env) =
        (fun i => (args i).eval (borrowBCI N hN) σ₁ env) := by
      funext i
      have hlt := weight_child_lt f args i
      exact ih i (by omega) (by omega)
    rw [hch_eq]
    have hch_val := fun i => validSub_eval hN σ₁ env hvalid₁ henv_g henv_b (args i)
      (Nat.le_trans (Nat.le_of_lt (weight_child_lt f args i)) hwM)
    exact hagree f _ (fun i => weight (args i))
      (fun i => weight_ge_two (args i))
      (fun i => by have := (hch_val i).2; have := weight_child_lt f args i; omega)
      (fun i => (hch_val i).1)
      hwk

/-- Core inductive separation lemma for Case 2:
    For any prime `N > M * M` and any `u ≠ v` with `weight u = weight v = k ≤ M`,
    there exist `σ` (valid at level `k`) and `env` separating `u` and `v` on the `b`-coordinate! -/
private theorem separate_same_weight_aux {arity : Nat → Nat} {N M : Nat}
    (hp : IsPrime N) (hpM : M * M < N) :
    ∀ k, k ≤ M → ∀ (u v : HyperTerm arity),
      weight u = k → weight v = k → u ≠ v →
      ∃ (σ : ∀ f, BCITerm (arity f + 1)) (env : Nat → BorrowElem N),
        ValidSub (N := N) (M := M) (by have := hp.1; omega) k σ ∧
        (∀ x, (env x).2.val = N - 2) ∧
        (∀ x, M + 1 ≤ (env x).1) ∧
        (u.eval (borrowBCI N (by have := hp.1; omega)) σ env).1 ≠
        (v.eval (borrowBCI N (by have := hp.1; omega)) σ env).1 := by
  have hN0 : 0 < N := by have := hp.1; omega
  have hN2 : 2 ≤ N := hp.1
  have hMltN : M < N := by have := Nat.le_mul_self M; omega
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkM u v hu hv hne
    -- Base tau substitution
    let σ₀ : ∀ f, BCITerm (arity f + 1) := fun f => tauTerm N (arity f)
    have hvalid₀ : ∀ level, ValidSub (N := N) (M := M) hN0 level σ₀ := by
      intro level f xs a' ha'2 _ hg hsum
      have htau := eval_tauTerm hN2 (arity f) xs a'
        (fun i => by have := ha'2 i; omega) hg (by omega)
      simp only [σ₀]
      rw [htau]
      exact ⟨rfl, by omega, fun _ => rfl⟩
    cases u with
    | var x =>
      cases v with
      | var y =>
        have hxy : x ≠ y := fun h => hne (congrArg HyperTerm.var h)
        let env : Nat → BorrowElem N := fun z =>
          if z = y then (M + 1, ⟨N - 2, by omega⟩) else (M + 2, ⟨N - 2, by omega⟩)
        refine ⟨σ₀, env, hvalid₀ k, ?_, ?_, ?_⟩
        · intro z; simp only [env]; split <;> rfl
        · intro z; simp only [env]; split <;> simp
        · simp only [HyperTerm.eval, env, hxy, ↓reduceIte]; omega
      | app f₂ args₂ =>
        have := weight_app_ge_four f₂ args₂
        simp [weight] at hu; omega
    | app f₁ args₁ =>
      cases v with
      | var y =>
        have := weight_app_ge_four f₁ args₁
        simp [weight] at hv; omega
      | app f₂ args₂ =>
        by_cases hsame : ∃ h : f₁ = f₂, ∀ i, weight (args₁ i) = weight (args₂ (h ▸ i))
        · -- Subcase 2d: same root symbol f₁ = f₂ and identical child weights!
          rcases hsame with ⟨rfl, hcw⟩
          -- Find a differing child index i
          have hex : ∃ i, args₁ i ≠ args₂ i := by
            exact Classical.byContradiction fun hall => by
              apply hne
              congr 1
              funext i
              exact Classical.byContradiction fun hni => hall ⟨i, hni⟩
          obtain ⟨idx, hidx⟩ := hex
          let k' := weight (args₁ idx)
          have hk'lt : k' < k := by rw [← hu]; exact weight_child_lt f₁ args₁ idx
          have hk'2 : weight (args₂ idx) = k' := (hcw idx).symm
          obtain ⟨σ', env, hvalid', henv_g, henv_b, hsep_idx⟩ :=
            ih k' hk'lt (by omega) (args₁ idx) (args₂ idx) rfl hk'2 hidx
          -- Evaluate children under σ'
          let val₁ := fun i => (args₁ i).eval (borrowBCI N hN0) σ' env
          let val₂ := fun i => (args₂ i).eval (borrowBCI N hN0) σ' env
          have hval₁ := fun i => validSub_eval hN0 σ' env hvalid' henv_g henv_b (args₁ i)
            (by have := weight_child_lt f₁ args₁ i; omega)
          have hval₂ := fun i => validSub_eval hN0 σ' env hvalid' henv_g henv_b (args₂ i)
            (by have := weight_child_lt f₁ args₂ i; omega)
          by_cases h0ne : (val₁ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).1 ≠
              (val₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).1
          · -- Already separated by child 0!
            have hvalid_k : ValidSub (M := M) hN0 k σ' := by
              intro f xs a' ha'2 hb hg hsum
              have hr := hvalid' f xs a' ha'2 hb hg hsum
              refine ⟨hr.1, ?_, fun hgt => hr.2.2 (by omega)⟩
              by_cases hle : finSum (fun i => 2 * a' i) ≤ k'
              · have hle2 : finSum (fun i => 2 * a' i) ≤ k := by omega
                have := hr.2.1; simp [hle] at this; simp [hle2]; omega
              · have heq := hr.2.2 (by omega)
                rw [heq]; omega
            refine ⟨σ', env, hvalid_k, henv_g, henv_b, ?_⟩
            have hu_eq := (hvalid' f₁ val₁ (fun i => weight (args₁ i))
              (fun i => weight_ge_two (args₁ i))
              (fun i => by
                dsimp only [val₁]
                have h2 := (hval₁ i).2
                have hlt := weight_child_lt f₁ args₁ i
                have h1 : weight (args₁ i) < k := by rw [← hu]; exact hlt
                omega)
              (fun i => (hval₁ i).1)
              (by change weight (.app f₁ args₁) ≤ M; omega)).2.2 (by change k' < weight (.app f₁ args₁); omega)
            have hv_eq := (hvalid' f₁ val₂ (fun i => weight (args₂ i))
              (fun i => weight_ge_two (args₂ i))
              (fun i => by
                dsimp only [val₂]
                have h2 := (hval₂ i).2
                have hlt := weight_child_lt f₁ args₂ i
                have h1 : weight (args₂ i) < k := by rw [← hv]; exact hlt
                omega)
              (fun i => (hval₂ i).1)
              (by change weight (.app f₁ args₂) ≤ M; omega)).2.2 (by change k' < weight (.app f₁ args₂); omega)
            simp only [HyperTerm.eval]
            rw [hu_eq, hv_eq]
            exact h0ne
          · -- Child 0 has equal b-values; add penalty at (f₁, weight ∘ args₁) using gtTerm on idx!
            have h0eq : (val₁ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).1 =
                (val₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).1 := by omega
            let b_min := min (val₁ idx).1 (val₂ idx).1
            obtain ⟨D, hD⟩ := exists_DeltaTuple hp hpM (fun i => weight (args₁ i))
              (fun i => weight_ge_two (args₁ i))
              (fun i => by have := weight_child_lt f₁ args₁ i; omega)
            obtain ⟨didx, hdidx⟩ := exists_deltaTerm hp hpM
              (weight_ge_two (args₁ idx))
              (by have := weight_child_lt f₁ args₁ idx; omega)
              (.var idx)
            let pen : BCITerm (arity f₁ + 1) := b0AndTerm D (gtTerm (.var idx) didx b_min)
            let σ : ∀ f, BCITerm (arity f + 1) := fun f =>
              if h : f = f₁ then h ▸ .mul (σ' f₁) pen else σ' f
            -- Show pen evaluates to (0, 0) unless a' = weight ∘ args₁
            have hpen_eval : ∀ (xs : Fin (arity f₁ + 1) → BorrowElem N) (a' : Fin (arity f₁ + 1) → Nat),
                (∀ i, 2 ≤ a' i) → (∀ i, a' i ≤ M) → (∀ i, 1 ≤ (xs i).1) →
                (∀ i, (xs i).2.val = N - a' i) →
                pen.eval (borrowBCI N hN0) xs =
                  (if (∀ i, a' i = weight (args₁ i)) ∧ b_min < (xs idx).1 then 1 else 0, ⟨0, hN0⟩) := by
              intro xs a' ha'2 ha'M hb hg
              have hDv := hD xs a' ha'2 ha'M hb hg
              have hdv := hdidx xs (a' idx) (ha'2 idx) (ha'M idx) (hb idx) (hg idx)
              let bp := decide (∀ i, a' i = weight (args₁ i))
              let bd := decide (a' idx = weight (args₁ idx))
              have hDv' : D.eval (borrowBCI N hN0) xs = (if bp then 1 else 0, ⟨0, hN0⟩) := by
                rw [hDv]; simp [bp]
              have hdv' : didx.eval (borrowBCI N hN0) xs = (if bd then 1 else 0, ⟨0, hN0⟩) := by
                rw [hdv]; simp [bd]
              have hgtv := eval_gtTerm hN0 (.var idx) didx b_min xs bd hdv'
              simp only [pen]
              rw [eval_b0AndTerm hN0 D (gtTerm (.var idx) didx b_min) xs bp
                    (bd && decide (b_min < (xs idx).1)) hDv' hgtv]
              refine Prod.ext ?_ (Fin.ext rfl)
              have hiff : (bp && (bd && decide (b_min < (xs idx).1))) = true ↔
                  (∀ i, a' i = weight (args₁ i)) ∧ b_min < (xs idx).1 := by
                simp only [bp, bd, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨fun ⟨hA, _, hC⟩ => ⟨hA, hC⟩, fun ⟨hA, hC⟩ => ⟨hA, hA idx, hC⟩⟩
              split <;> split
              · rfl
              · next ht hn => exact absurd (hiff.mp ht) hn
              · next hnt h => exact absurd (hiff.mpr h) hnt
              · rfl
            -- Prove ValidSub at level k for σ
            have hvalid_k : ValidSub (N := N) (M := M) hN0 k σ := by
              intro f xs a' ha'2 hb hg hsum
              have hr := hvalid' f xs a' ha'2 hb hg hsum
              by_cases hf : f = f₁
              · subst hf
                simp only [σ, ↓reduceDIte, BCITerm.eval]
                have ha'M : ∀ i, a' i ≤ M := fun i => by
                  have := finSum_pos (fun j => 2 * a' j) i; omega
                rw [hpen_eval xs a' ha'2 ha'M hb hg]
                generalize (σ' f).eval (borrowBCI N hN0) xs = vprev at hr ⊢
                simp only [borrowBCI, borrowMul, hr.1]
                refine ⟨?_, ?_, ?_⟩
                · simp only [Nat.sub_zero]
                  have hpos : 0 < finSum (fun i => 2 * a' i) := by
                    have := finSum_pos (fun j => 2 * a' j) ⟨0, Nat.zero_lt_succ (arity f)⟩
                    have := ha'2 ⟨0, Nat.zero_lt_succ (arity f)⟩; omega
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · have hng : ¬ (0 > N - finSum (fun i => 2 * a' i)) := by omega
                  simp only [hng, ↓reduceIte, Nat.sub_zero]
                  by_cases hmatch : ∀ i, a' i = weight (args₁ i)
                  · have hsum_k : finSum (fun i => 2 * a' i) = k := by
                      rw [← hu]; exact finSum_congr (fun i => by rw [hmatch i])
                    have heq_prev := hr.2.2 (by omega)
                    rw [heq_prev]
                    simp only [hsum_k, Nat.le_refl, ↓reduceIte]
                    split <;> omega
                  · simp only [hmatch, false_and, ↓reduceIte, Nat.sub_zero]
                    by_cases hle' : finSum (fun i => 2 * a' i) ≤ k'
                    · have hle2 : finSum (fun i => 2 * a' i) ≤ k := by omega
                      have := hr.2.1; simp [hle'] at this; simp [hle2]; omega
                    · have heq_prev := hr.2.2 (by omega)
                      rw [heq_prev]; omega
                · intro hgt
                  have hng : ¬ (0 > N - finSum (fun i => 2 * a' i)) := by omega
                  simp only [hng, ↓reduceIte, Nat.sub_zero]
                  have hnm : ¬ (∀ i, a' i = weight (args₁ i)) := by
                    intro hmatch
                    have hsum_k : finSum (fun i => 2 * a' i) = k := by
                      rw [← hu]; exact finSum_congr (fun i => by rw [hmatch i])
                    omega
                  simp only [hnm, false_and, ↓reduceIte, Nat.sub_zero]
                  exact hr.2.2 (by omega)
              · simp only [σ, hf, ↓reduceDIte]
                refine ⟨hr.1, ?_, fun hgt => hr.2.2 (by omega)⟩
                by_cases hle' : finSum (fun i => 2 * a' i) ≤ k'
                · have hle2 : finSum (fun i => 2 * a' i) ≤ k := by omega
                  have := hr.2.1; simp [hle'] at this; simp [hle2]; omega
                · have heq_prev := hr.2.2 (by omega)
                  rw [heq_prev]; omega
            -- Show σ agrees with σ' on all inputs of output weight < k
            have hagree : ∀ (f : Nat) (xs : Fin (arity f + 1) → BorrowElem N) (a' : Fin (arity f + 1) → Nat),
                (∀ i, 2 ≤ a' i) → (∀ i, 1 ≤ (xs i).1) → (∀ i, (xs i).2.val = N - a' i) →
                finSum (fun i => 2 * a' i) < k →
                (σ f).eval (borrowBCI N hN0) xs = (σ' f).eval (borrowBCI N hN0) xs := by
              intro f xs a' ha'2 hb hg hlt
              by_cases hf : f = f₁
              · subst hf
                simp only [σ, ↓reduceDIte, BCITerm.eval]
                have ha'M : ∀ i, a' i ≤ M := fun i => by
                  have := finSum_pos (fun j => 2 * a' j) i; omega
                rw [hpen_eval xs a' ha'2 ha'M hb hg]
                have hnm : ¬ (∀ i, a' i = weight (args₁ i)) := by
                  intro hmatch
                  have hsum_k : finSum (fun i => 2 * a' i) = k := by
                    rw [← hu]; exact finSum_congr (fun i => by rw [hmatch i])
                  omega
                simp only [hnm, false_and, ↓reduceIte]
                exact (borrowBCI N hN0).mul_zero _
              · simp only [σ, hf, ↓reduceDIte]
            have hvalid'_km1 : ValidSub (M := M) hN0 (k - 1) σ' := by
              intro f xs a' ha'2 hb hg hsum
              have hr := hvalid' f xs a' ha'2 hb hg hsum
              refine ⟨hr.1, ?_, fun hgt => hr.2.2 (by omega)⟩
              by_cases hle' : finSum (fun i => 2 * a' i) ≤ k'
              · have hle2 : finSum (fun i => 2 * a' i) ≤ k - 1 := by omega
                have := hr.2.1; simp [hle'] at this; simp [hle2]; omega
              · have heq_prev := hr.2.2 (by omega)
                rw [heq_prev]; omega
            have hch1 : (fun i => (args₁ i).eval (borrowBCI N hN0) σ env) = val₁ := by
              funext i
              have hlt := weight_child_lt f₁ args₁ i
              exact eval_unchanged_below hN0 σ' σ env hvalid'_km1 henv_g henv_b hagree
                (args₁ i) (by omega) (by omega)
            have hch2 : (fun i => (args₂ i).eval (borrowBCI N hN0) σ env) = val₂ := by
              funext i
              have hlt := weight_child_lt f₁ args₂ i
              exact eval_unchanged_below hN0 σ' σ env hvalid'_km1 henv_g henv_b hagree
                (args₂ i) (by omega) (by omega)
            refine ⟨σ, env, hvalid_k, henv_g, henv_b, ?_⟩
            simp only [HyperTerm.eval, hch1, hch2, σ, ↓reduceDIte, BCITerm.eval]
            have h1_prev := hvalid' f₁ val₁ (fun i => weight (args₁ i))
              (fun i => weight_ge_two (args₁ i))
              (fun i => by
                dsimp only [val₁]
                have h2 := (hval₁ i).2
                have hlt := weight_child_lt f₁ args₁ i
                have h1 : weight (args₁ i) < k := by rw [← hu]; exact hlt
                omega)
              (fun i => (hval₁ i).1)
              (by change weight (.app f₁ args₁) ≤ M; omega)
            have h2_prev := hvalid' f₁ val₂ (fun i => weight (args₂ i))
              (fun i => weight_ge_two (args₂ i))
              (fun i => by
                dsimp only [val₂]
                have h2 := (hval₂ i).2
                have hlt := weight_child_lt f₁ args₂ i
                have h1 : weight (args₂ i) < k := by rw [← hv]; exact hlt
                omega)
              (fun i => (hval₂ i).1)
              (by change weight (.app f₁ args₂) ≤ M; omega)
            have hb1_prev : ((σ' f₁).eval (borrowBCI N hN0) val₁).1 =
                (val₁ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).1 :=
              h1_prev.2.2 (by change k' < weight (.app f₁ args₁); omega)
            have hb2_prev : ((σ' f₁).eval (borrowBCI N hN0) val₂).1 =
                (val₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).1 :=
              h2_prev.2.2 (by change k' < weight (.app f₁ args₂); omega)
            rw [hpen_eval val₁ (fun i => weight (args₁ i))
                  (fun i => weight_ge_two (args₁ i))
                  (fun i => by have hlt := weight_child_lt f₁ args₁ i; omega)
                  (fun i => by
                    dsimp only [val₁]
                    have h2 := (hval₁ i).2
                    have hlt := weight_child_lt f₁ args₁ i
                    have h1 : weight (args₁ i) < k := by rw [← hu]; exact hlt
                    omega)
                  (fun i => (hval₁ i).1),
                hpen_eval val₂ (fun i => weight (args₂ i))
                  (fun i => weight_ge_two (args₂ i))
                  (fun i => by have hlt := weight_child_lt f₁ args₂ i; omega)
                  (fun i => by
                    dsimp only [val₂]
                    have h2 := (hval₂ i).2
                    have hlt := weight_child_lt f₁ args₂ i
                    have h1 : weight (args₂ i) < k := by rw [← hv]; exact hlt
                    omega)
                  (fun i => (hval₂ i).1)]
            generalize (σ' f₁).eval (borrowBCI N hN0) val₁ = vp1 at hb1_prev ⊢
            generalize (σ' f₁).eval (borrowBCI N hN0) val₂ = vp2 at hb2_prev ⊢
            simp only [borrowBCI, borrowMul, hb1_prev, hb2_prev, h0eq]
            have hng1 : ¬ (0 > vp1.2.val) := by omega
            have hng2 : ¬ (0 > vp2.2.val) := by omega
            simp only [hng1, hng2, ↓reduceIte, Nat.sub_zero]
            have hm2 : ∀ i, weight (args₂ i) = weight (args₁ i) := fun i => (hcw i).symm
            have hge2 : 2 ≤ (val₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).1 := by
              have h2 : M + 3 - weight (args₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩) ≤
                  (val₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).1 :=
                (hval₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩).2
              have hlt := weight_child_lt f₁ args₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩
              have h1 : weight (args₂ ⟨0, Nat.zero_lt_succ (arity f₁)⟩) < k := by rw [← hv]; exact hlt
              omega
            by_cases hlt1 : b_min < (val₁ idx).1
            · have hnlt2 : ¬ (b_min < (val₂ idx).1) := by dsimp only [b_min] at hlt1 ⊢; omega
              simp only [forall_const, true_and, hm2, hlt1, hnlt2, ↓reduceIte]
              omega
            · have hlt2 : b_min < (val₂ idx).1 := by
                have hne_idx : (val₁ idx).1 ≠ (val₂ idx).1 := hsep_idx
                dsimp only [b_min] at hlt1 ⊢; omega
              simp only [forall_const, true_and, hm2, hlt1, hlt2, ↓reduceIte]
              omega
        · -- Subcase 2c: f₁ ≠ f₂ OR child weight tuples differ!
          -- Kill ONLY (f₂, weight ∘ args₂) by subtracting 1 from M + 2!
          obtain ⟨D, hD⟩ := exists_DeltaTuple hp hpM (fun i => weight (args₂ i))
            (fun i => weight_ge_two (args₂ i))
            (fun i => by have := weight_child_lt f₂ args₂ i; omega)
          let σ : ∀ f, BCITerm (arity f + 1) := fun f =>
            if h : f = f₂ then h ▸ .mul (tauTerm N (arity f₂)) D else tauTerm N (arity f)
          let env : Nat → BorrowElem N := fun _ => (M + 2, ⟨N - 2, by omega⟩)
          have hvalid_k : ValidSub (M := M) hN0 k σ := by
            intro f xs a' ha'2 hb hg hsum
            have htau := eval_tauTerm hN2 (arity f) xs a'
              (fun i => by have := ha'2 i; omega) hg (by omega)
            by_cases hf : f = f₂
            · subst hf
              simp only [σ, ↓reduceDIte, BCITerm.eval, htau]
              have ha'M : ∀ i, a' i ≤ M := fun i => by
                have := finSum_pos (fun j => 2 * a' j) i; omega
              rw [hD xs a' ha'2 ha'M hb hg]
              simp only [borrowBCI, borrowMul]
              have hng : ¬ (0 > N - finSum (fun i => 2 * a' i)) := by omega
              refine ⟨?_, ?_, ?_⟩
              · simp only [Nat.sub_zero]
                have hpos : 0 < finSum (fun i => 2 * a' i) := by
                  have := finSum_pos (fun j => 2 * a' j) ⟨0, Nat.zero_lt_succ (arity f)⟩
                  have := ha'2 ⟨0, Nat.zero_lt_succ (arity f)⟩; omega
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · simp only [hng, ↓reduceIte, Nat.sub_zero]
                by_cases hmatch : ∀ i, a' i = weight (args₂ i)
                · have hsum_k : finSum (fun i => 2 * a' i) = k := by
                    rw [← hv]; exact finSum_congr (fun i => by rw [hmatch i])
                  split <;> omega
                · split <;> omega
              · intro hgt
                simp only [hng, ↓reduceIte, Nat.sub_zero]
                have hnm : ¬ (∀ i, a' i = weight (args₂ i)) := by
                  intro hmatch
                  have hsum_k : finSum (fun i => 2 * a' i) = k := by
                    rw [← hv]; exact finSum_congr (fun i => by rw [hmatch i])
                  omega
                simp [hnm]
            · simp only [σ, hf, ↓reduceDIte]
              rw [htau]
              exact ⟨rfl, by omega, fun _ => rfl⟩
          -- Every term of weight < k evaluates to (M + 2, N - weight w)!
          have heval_lt : ∀ w : HyperTerm arity, weight w < k →
              w.eval (borrowBCI N hN0) σ env = (M + 2, ⟨N - weight w, by
                have := weight_ge_two w; omega⟩) := by
            intro w hwk
            induction w with
            | var x => rfl
            | app f args ihw =>
              have hch : ∀ i, (args i).eval (borrowBCI N hN0) σ env =
                  (M + 2, ⟨N - weight (args i), by have := weight_ge_two (args i); omega⟩) :=
                fun i => ihw i (Nat.lt_trans (weight_child_lt f args i) hwk)
              have htau := eval_tauTerm hN2 (arity f)
                (fun i => (args i).eval (borrowBCI N hN0) σ env)
                (fun i => weight (args i))
                (fun i => by have := weight_ge_two (args i); omega)
                (fun i => by rw [hch i])
                (by change weight (.app f args) < N; omega)
              simp only [HyperTerm.eval]
              by_cases hf : f = f₂
              · subst hf
                simp only [σ, ↓reduceDIte, BCITerm.eval, htau]
                rw [hD _ (fun i => weight (args i))
                  (fun i => weight_ge_two (args i))
                  (fun i => by have := weight_child_lt f args i; omega)
                  (fun i => by rw [hch i]; omega)
                  (fun i => by rw [hch i])]
                have hnm : ¬ (∀ i, weight (args i) = weight (args₂ i)) := by
                  intro hmatch
                  have hsum_k : weight (.app f args) = k := by
                    rw [← hv]; exact finSum_congr (fun i => by rw [hmatch i])
                  omega
                simp only [hnm, ↓reduceIte]
                rw [hch ⟨0, Nat.zero_lt_succ (arity f)⟩]
                simp only [borrowBCI, borrowMul, Nat.sub_zero]
                apply Prod.ext
                · have hng : ¬ (0 > N - finSum (fun i => 2 * weight (args i))) := by omega
                  simp only [hng, ↓reduceIte, Nat.sub_zero]
                · apply Fin.ext
                  simp only
                  have hpos : 0 < finSum (fun i => 2 * weight (args i)) := by
                    have := weight_ge_two (.app f args); change 2 ≤ finSum (fun i => 2 * weight (args i)) at this; omega
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rfl
              · simp only [σ, hf, ↓reduceDIte, htau, hch ⟨0, Nat.zero_lt_succ (arity f)⟩]
                rfl
          refine ⟨σ, env, hvalid_k, fun _ => rfl, fun _ => by simp [env], ?_⟩
          have hch1 : ∀ i, (args₁ i).eval (borrowBCI N hN0) σ env =
              (M + 2, ⟨N - weight (args₁ i), by have := weight_ge_two (args₁ i); omega⟩) :=
            fun i => heval_lt (args₁ i) (by rw [← hu]; exact weight_child_lt f₁ args₁ i)
          have hch2 : ∀ i, (args₂ i).eval (borrowBCI N hN0) σ env =
              (M + 2, ⟨N - weight (args₂ i), by have := weight_ge_two (args₂ i); omega⟩) :=
            fun i => heval_lt (args₂ i) (by rw [← hv]; exact weight_child_lt f₂ args₂ i)
          have htau1 := eval_tauTerm hN2 (arity f₁)
            (fun i => (args₁ i).eval (borrowBCI N hN0) σ env)
            (fun i => weight (args₁ i))
            (fun i => by have := weight_ge_two (args₁ i); omega)
            (fun i => by rw [hch1 i])
            (by change weight (.app f₁ args₁) < N; omega)
          have htau2 := eval_tauTerm hN2 (arity f₂)
            (fun i => (args₂ i).eval (borrowBCI N hN0) σ env)
            (fun i => weight (args₂ i))
            (fun i => by have := weight_ge_two (args₂ i); omega)
            (fun i => by rw [hch2 i])
            (by change weight (.app f₂ args₂) < N; omega)
          -- Compute b(v) = M + 1
          have hbv : (HyperTerm.eval (borrowBCI N hN0) σ env (.app f₂ args₂)).1 = M + 1 := by
            simp only [HyperTerm.eval, σ, ↓reduceDIte, BCITerm.eval, htau2]
            rw [hD _ (fun i => weight (args₂ i))
              (fun i => weight_ge_two (args₂ i))
              (fun i => by have := weight_child_lt f₂ args₂ i; omega)
              (fun i => by rw [hch2 i]; omega)
              (fun i => by rw [hch2 i]),
              hch2 ⟨0, Nat.zero_lt_succ (arity f₂)⟩]
            simp only [borrowBCI, borrowMul, forall_const, ↓reduceIte]
            have hng : ¬ (0 > N - finSum (fun i => 2 * weight (args₂ i))) := by omega
            simp only [hng, ↓reduceIte, Nat.sub_zero]
            omega
          -- Compute b(u) = M + 2
          have hbu : (HyperTerm.eval (borrowBCI N hN0) σ env (.app f₁ args₁)).1 = M + 2 := by
            by_cases hf : f₁ = f₂
            · subst hf
              have hnm : ¬ (∀ i, weight (args₁ i) = weight (args₂ i)) :=
                fun h => hsame ⟨rfl, h⟩
              simp only [HyperTerm.eval, σ, ↓reduceDIte, BCITerm.eval, htau1]
              rw [hD _ (fun i => weight (args₁ i))
                (fun i => weight_ge_two (args₁ i))
                (fun i => by have := weight_child_lt f₁ args₁ i; omega)
                (fun i => by rw [hch1 i]; omega)
                (fun i => by rw [hch1 i]),
                hch1 ⟨0, Nat.zero_lt_succ (arity f₁)⟩]
              simp only [hnm, ↓reduceIte, borrowBCI, borrowMul]
              have hng : ¬ (0 > N - finSum (fun i => 2 * weight (args₁ i))) := by omega
              simp only [hng, ↓reduceIte, Nat.sub_zero]
            · simp only [HyperTerm.eval, σ, hf, ↓reduceDIte, htau1,
                         hch1 ⟨0, Nat.zero_lt_succ (arity f₁)⟩]
          rw [hbu, hbv]; omega

/-- Main Theorem 1: A hyperidentity `w₁ = w₂` (of arbitrary positive arities)
    is a termal hyperidentity of the class of BCI-algebras iff `w₁ = w₂`. -/
theorem bci_termal_hyperidentity_iff (arity : Nat → Nat) (w₁ w₂ : HyperTerm arity) :
    IsTermalHyperidentityBCI arity w₁ w₂ ↔ w₁ = w₂ := by
  constructor
  · intro hth
    exact Classical.byContradiction fun hne => by
      by_cases hw : weight w₁ = weight w₂
      · let M := weight w₁
        obtain ⟨N, hNM, hp⟩ := exists_prime_gt (M * M)
        obtain ⟨σ, env, _, _, _, hsep⟩ :=
          separate_same_weight_aux hp hNM M (Nat.le_refl M) w₁ w₂ rfl hw.symm hne
        have heq := hth (BorrowElem N) (borrowBCI N (by have := Nat.le_mul_self M; omega)) σ env
        exact hsep (congrArg Prod.fst heq)
      · exact separate_diff_weight w₁ w₂ hw hth
  · rintro rfl _ _ _ _; rfl

/-- Main Theorem 2: A hyperidentity `w₁ = w₂` (of arbitrary positive arities)
    is a termal hyperidentity of the class of BCH-algebras iff `w₁ = w₂`. -/
theorem bch_termal_hyperidentity_iff (arity : Nat → Nat) (w₁ w₂ : HyperTerm arity) :
    IsTermalHyperidentityBCH arity w₁ w₂ ↔ w₁ = w₂ := by
  constructor
  · intro hth
    exact (bci_termal_hyperidentity_iff arity w₁ w₂).mp (bch_termal_implies_bci hth)
  · rintro rfl _ _ _ _; rfl

/-- Main Theorem 3: Every algebra `(β, ops)` of any positive-arity signature satisfies
    all termal hyperidentities of BCI-algebras (and of BCH-algebras). -/
theorem every_algebra_satisfies_bci_termal_hyperidentities
    (arity : Nat → Nat) (β : Type u)
    (ops : ∀ f, (Fin (arity f + 1) → β) → β)
    (w₁ w₂ : HyperTerm arity)
    (h : IsTermalHyperidentityBCI arity w₁ w₂)
    (env : Nat → β) :
    w₁.evalAlg ops env = w₂.evalAlg ops env := by
  have heq : w₁ = w₂ := (bci_termal_hyperidentity_iff arity w₁ w₂).mp h
  rw [heq]

theorem every_algebra_satisfies_bch_termal_hyperidentities
    (arity : Nat → Nat) (β : Type u)
    (ops : ∀ f, (Fin (arity f + 1) → β) → β)
    (w₁ w₂ : HyperTerm arity)
    (h : IsTermalHyperidentityBCH arity w₁ w₂)
    (env : Nat → β) :
    w₁.evalAlg ops env = w₂.evalAlg ops env := by
  have heq : w₁ = w₂ := (bch_termal_hyperidentity_iff arity w₁ w₂).mp h
  rw [heq]

/-! ## Section 7: Exact Unary Characterization for BCK-Algebras and BCC-Algebras -/

/-- Every unary term operation in a BCK-algebra is either `0` or `id`. -/
theorem bck_unary_term_dichotomy {α : Type u} (A : BCKAlgebra α) (t : BCITerm 1) :
    (∀ x, t.eval A.toBCIAlgebra (fun _ => x) = A.zero) ∨
    (∀ x, t.eval A.toBCIAlgebra (fun _ => x) = x) := by
  induction t with
  | zero => exact Or.inl (fun _ => rfl)
  | var i => exact Or.inr (fun _ => rfl)
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with h1 | h1 <;> rcases ih₂ with h2 | h2
    · exact Or.inl (fun x => by simp [BCITerm.eval, h1 x, h2 x, A.bci3])
    · exact Or.inl (fun x => by simp [BCITerm.eval, h1 x, h2 x, A.bck5])
    · exact Or.inr (fun x => by simp [BCITerm.eval, h1 x, h2 x, A.toBCIAlgebra.mul_zero])
    · exact Or.inl (fun x => by simp [BCITerm.eval, h1 x, h2 x, A.bci3])

def BCITerm.evalBCC {α : Type u} (A : BCCAlgebra α) : BCITerm r → (Fin r → α) → α
  | .zero, _ => A.zero
  | .var i, xs => xs i
  | .mul t₁ t₂, xs => A.mul (t₁.evalBCC A xs) (t₂.evalBCC A xs)

/-- Every unary term operation in a BCC-algebra is either `0` or `id`. -/
theorem bcc_unary_term_dichotomy {α : Type u} (A : BCCAlgebra α) (t : BCITerm 1) :
    (∀ x, t.evalBCC A (fun _ => x) = A.zero) ∨
    (∀ x, t.evalBCC A (fun _ => x) = x) := by
  induction t with
  | zero => exact Or.inl (fun _ => rfl)
  | var i => exact Or.inr (fun _ => rfl)
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with h1 | h1 <;> rcases ih₂ with h2 | h2
    · exact Or.inl (fun x => by simp [BCITerm.evalBCC, h1 x, h2 x, A.bcc2])
    · exact Or.inl (fun x => by simp [BCITerm.evalBCC, h1 x, h2 x, A.bcc3])
    · exact Or.inr (fun x => by simp [BCITerm.evalBCC, h1 x, h2 x, A.bcc4])
    · exact Or.inl (fun x => by simp [BCITerm.evalBCC, h1 x, h2 x, A.bcc2])

/-- Unary hyperterms (all functional variables have arity 1). -/
abbrev UnaryArity : Nat → Nat := fun _ => 0

def HyperTerm.unaryVar : HyperTerm UnaryArity → Nat
  | .var k => k
  | .app _ args => (args ⟨0, Nat.zero_lt_one⟩).unaryVar

def HyperTerm.hasFVar (g : Nat) : HyperTerm UnaryArity → Prop
  | .var _ => False
  | .app f args => f = g ∨ (args ⟨0, Nat.zero_lt_one⟩).hasFVar g

/-- The 2-element BCK-algebra `B_2 = ({false, true}, x && !y, false)`. -/
def B2 : BCKAlgebra Bool where
  mul a b := a && !b
  zero := false
  le a b := a = false ∨ b = true
  le_refl := by intro x; cases x <;> simp
  le_trans := by intro x y z h1 h2; cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm := by intro x y h1 h2; cases x <;> cases y <;> simp_all
  bci1 := by intro x y z; cases x <;> cases y <;> cases z <;> simp
  bci2 := by intro x y; cases x <;> cases y <;> simp
  bci3 := by intro x; cases x <;> simp
  bci4 := by intro x y; cases x <;> cases y <;> simp
  bci5 := by intro x h; cases x <;> simp_all
  bck5 := by intro x; cases x <;> simp

def IsUnaryTermalHyperidentityBCK (w₁ w₂ : HyperTerm UnaryArity) : Prop :=
  ∀ (α : Type) (A : BCKAlgebra α) (σ : ∀ _ : Nat, BCITerm 1) (env : Nat → α),
    w₁.eval A.toBCIAlgebra σ env = w₂.eval A.toBCIAlgebra σ env

/-- Exact characterization of unary termal hyperidentities of BCK-algebras:
    a unary hyperidentity `w₁ = w₂` holds termally in all BCK-algebras iff
    `w₁` and `w₂` have the same object variable and the same set of functional variables. -/
theorem bck_unary_termal_hyperidentity_iff (w₁ w₂ : HyperTerm UnaryArity) :
    IsUnaryTermalHyperidentityBCK w₁ w₂ ↔
      w₁.unaryVar = w₂.unaryVar ∧ ∀ g, w₁.hasFVar g ↔ w₂.hasFVar g := by
  constructor
  · intro hth
    constructor
    · -- Substitute id for all functional variables in B2
      let σ_id : ∀ _ : Nat, BCITerm 1 := fun _ => .var ⟨0, Nat.zero_lt_one⟩
      let env : Nat → Bool := fun k => decide (k = w₁.unaryVar)
      have hev : ∀ w : HyperTerm UnaryArity,
          w.eval B2.toBCIAlgebra σ_id env = env w.unaryVar := by
        intro w
        induction w with
        | var k => rfl
        | app f args ih =>
          simp only [HyperTerm.eval, σ_id, BCITerm.eval, HyperTerm.unaryVar]
          exact ih ⟨0, Nat.zero_lt_one⟩
      have h1 := hth Bool B2 σ_id env
      rw [hev w₁, hev w₂] at h1
      simp only [env, decide_true] at h1
      exact (decide_eq_true_eq.mp h1.symm).symm
    · -- For each g, substitute 0 for g and id for all f ≠ g in B2
      intro g
      let σ_g : ∀ _ : Nat, BCITerm 1 := fun f =>
        if f = g then .zero else .var ⟨0, Nat.zero_lt_one⟩
      let env_t : Nat → Bool := fun _ => true
      have hev : ∀ w : HyperTerm UnaryArity,
          w.eval B2.toBCIAlgebra σ_g env_t = false ↔ w.hasFVar g := by
        intro w
        induction w with
        | var k => simp [HyperTerm.eval, env_t, HyperTerm.hasFVar]
        | app f args ih =>
          simp only [HyperTerm.eval, σ_g, HyperTerm.hasFVar]
          by_cases hf : f = g
          · subst hf; simp [BCITerm.eval, B2]
          · simp only [hf, ↓reduceIte, BCITerm.eval, false_or]
            exact ih ⟨0, Nat.zero_lt_one⟩
      have h1 := hth Bool B2 σ_g env_t
      rw [← hev w₁, ← hev w₂, h1]
  · rintro ⟨hvar, hfvar⟩ α A σ env
    -- For any BCK-algebra A and σ, every σ f is either constantly 0 or id
    have eval_char : ∀ w : HyperTerm UnaryArity,
        ((∃ g, w.hasFVar g ∧ ∀ x, (σ g).eval A.toBCIAlgebra (fun _ => x) = A.zero) →
          w.eval A.toBCIAlgebra σ env = A.zero) ∧
        ((∀ g, w.hasFVar g → ∀ x, (σ g).eval A.toBCIAlgebra (fun _ => x) = x) →
          w.eval A.toBCIAlgebra σ env = env w.unaryVar) := by
      intro w
      induction w with
      | var k =>
        exact ⟨(fun ⟨_, ⟨h, _⟩⟩ => by cases h), fun _ => rfl⟩
      | app f args ih =>
        obtain ⟨ih_z, ih_id⟩ := ih ⟨0, Nat.zero_lt_one⟩
        have hfun : (fun i : Fin 1 => HyperTerm.eval A.toBCIAlgebra σ env (args i)) =
            (fun _ => HyperTerm.eval A.toBCIAlgebra σ env (args ⟨0, Nat.zero_lt_one⟩)) := by
          funext i
          have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          rw [this]
        constructor
        · rintro ⟨g, hg, hz⟩
          simp only [HyperTerm.eval]
          rw [hfun]
          cases hg with
          | inl hfg =>
            subst hfg; exact hz _
          | inr hsub =>
            have harg := ih_z ⟨g, hsub, hz⟩
            rcases bck_unary_term_dichotomy A (σ f) with hf0 | hfid
            · exact hf0 _
            · rw [hfid, harg]
        · intro hall
          simp only [HyperTerm.eval, HyperTerm.unaryVar]
          rw [hfun, hall f (Or.inl rfl)]
          exact ih_id (fun g hg => hall g (Or.inr hg))
    by_cases hex : ∃ g, w₁.hasFVar g ∧ ∀ x, (σ g).eval A.toBCIAlgebra (fun _ => x) = A.zero
    · obtain ⟨g, hg1, hgz⟩ := hex
      have h1 := (eval_char w₁).1 ⟨g, hg1, hgz⟩
      have h2 := (eval_char w₂).1 ⟨g, (hfvar g).mp hg1, hgz⟩
      rw [h1, h2]
    · have hall1 : ∀ g, w₁.hasFVar g → ∀ x, (σ g).eval A.toBCIAlgebra (fun _ => x) = x := by
        intro g hg1
        rcases bck_unary_term_dichotomy A (σ g) with hz | hid
        · exfalso; exact hex ⟨g, hg1, hz⟩
        · exact hid
      have hall2 : ∀ g, w₂.hasFVar g → ∀ x, (σ g).eval A.toBCIAlgebra (fun _ => x) = x :=
        fun g hg2 => hall1 g ((hfvar g).mpr hg2)
      rw [(eval_char w₁).2 hall1, (eval_char w₂).2 hall2, hvar]

#print axioms bci_termal_hyperidentity_iff
#print axioms bch_termal_hyperidentity_iff
#print axioms every_algebra_satisfies_bci_termal_hyperidentities
#print axioms every_algebra_satisfies_bch_termal_hyperidentities
#print axioms bck_unary_termal_hyperidentity_iff

end BCITermalHyperidentities
