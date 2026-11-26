import MagicSquares.Local

/-!
# Prime-power centres: `thm:primepower` and `cor:twoprimes`

The paper proves `thm:primepower` with `π`-adic valuations in `ℤ[i]` (`lem:val`)
and the count `lem:count`. Here we prove the same key fact by elementary means:

> If `E = ℓᵏ` with `ℓ` an odd prime, distinct elements of `T(E)` have distinct
> `ℓ`-adic valuations (`InT.eq_of_exactPow`).

Route:
1. `InT.decomp`: `p = ℓʲ p₁`, `q = ℓʲ q₁` with `gcd(p₁, q₁) = 1` and
   `p₁² + q₁² = ℓ^{2(k-j)}`; then `ℓ ∤ p₁ q₁`, so `pq` has valuation exactly `2j`
   (this is `lem:val` with `m = j`).
2. `primitive_rep_unique`: a primitive representation `a² + b² = ℓⁿ`, `a > b > 0`,
   is unique. From `(ad - bc)(ad + bc) = (a² - c²) ℓⁿ`, the prime power `ℓⁿ` divides
   one factor; a Cauchy–Schwarz bound then forces `ad = bc`, hence `(a, b) = (c, d)`.
   (This replaces unique factorization in `ℤ[i]`.)
3. `no_three`: the ultrametric argument of the paper.
4. `not_InT_two_pow`: `T(2ᵏ)` is empty (for `ℓ ≡ 3 mod 4` emptiness is not needed:
   step 2 works for every odd prime).

Valuations are expressed by `ExactPow ℓ e n`: `ℓᵉ ∣ n` and `ℓᵉ⁺¹ ∤ n`.
-/

namespace MagicSquares

/-! ## Exact prime-power divisibility -/

/-- `ℓ^e` exactly divides `n`. -/
def ExactPow (ℓ e n : ℕ) : Prop := ℓ ^ e ∣ n ∧ ¬ ℓ ^ (e + 1) ∣ n

theorem ExactPow.unique {ℓ e f n : ℕ} (h1 : ExactPow ℓ e n) (h2 : ExactPow ℓ f n) :
    e = f := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact h1.2 ((Nat.pow_dvd_pow ℓ h).trans h2.1)
  · exact h2.2 ((Nat.pow_dvd_pow ℓ h).trans h1.1)

theorem exactPow_mul {ℓ e u : ℕ} (hℓ : 0 < ℓ) (hu : ¬ ℓ ∣ u) : ExactPow ℓ e (ℓ ^ e * u) :=
  ⟨dvd_mul_right _ _, fun h => hu (by
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hℓ e)] at h
    exact h)⟩

/-- Ultrametric inequality, strict case. -/
theorem ExactPow.add {ℓ e f a b : ℕ} (ha : ExactPow ℓ e a) (hb : ExactPow ℓ f b) (h : e < f) :
    ExactPow ℓ e (a + b) := by
  have hb' : ℓ ^ (e + 1) ∣ b := (Nat.pow_dvd_pow ℓ h).trans hb.1
  exact ⟨dvd_add ha.1 ((Nat.pow_dvd_pow ℓ h.le).trans hb.1),
    fun hab => ha.2 ((Nat.dvd_add_left hb').mp hab)⟩

/-- Doubling does not change the exact power of an odd prime. -/
theorem ExactPow.two_mul {ℓ e b : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (h : ExactPow ℓ e b) :
    ExactPow ℓ e (2 * b) := by
  have hc : ∀ x, Nat.Coprime (ℓ ^ x) 2 := fun x =>
    Nat.Coprime.pow_left x ((Nat.coprime_primes hℓ Nat.prime_two).mpr hodd)
  exact ⟨Dvd.dvd.mul_left h.1 2, fun h2 => h.2 ((hc (e + 1)).dvd_of_dvd_mul_left h2)⟩

/-- If `x + y = z` and `x, y` have different exact exponents, `z` shares one of them. -/
theorem ExactPow.of_add {ℓ e f g x y z : ℕ} (hx : ExactPow ℓ e x) (hy : ExactPow ℓ f y)
    (hz : ExactPow ℓ g z) (hef : e ≠ f) (hxyz : x + y = z) : g = e ∨ g = f := by
  rcases Nat.lt_or_gt_of_ne hef with h | h
  · exact Or.inl ((hxyz ▸ hx.add hy h).unique hz).symm
  · exact Or.inr ((hxyz ▸ (add_comm y x) ▸ hy.add hx h).unique hz).symm

/-! ## Primitive representations of an odd prime power -/

/-- If `x² + y² = ℓⁿ` with `n ≠ 0` and `gcd(x, y) = 1`, then `ℓ ∤ x`. -/
theorem not_dvd_of_coprime_sq_add_sq {ℓ n x y : ℕ} (hℓ : ℓ.Prime) (hn : n ≠ 0)
    (hxy : x ^ 2 + y ^ 2 = ℓ ^ n) (hco : Nat.Coprime x y) : ¬ ℓ ∣ x := by
  intro hx
  have h1 : ℓ ∣ x ^ 2 + y ^ 2 := by rw [hxy]; exact dvd_pow_self ℓ hn
  have hy : ℓ ∣ y := hℓ.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hx two_ne_zero)).mp h1)
  have h1' := Nat.dvd_gcd hx hy
  rw [hco.gcd_eq_one] at h1'
  exact hℓ.one_lt.ne' (Nat.dvd_one.mp h1')

/-- A power of a prime dividing `X Y`, when the prime does not divide both, divides one. -/
theorem int_prime_pow_dvd_of_dvd_mul {ℓ n : ℕ} (hℓ : ℓ.Prime) {X Y : ℤ}
    (h : (ℓ : ℤ) ^ n ∣ X * Y) (hboth : ¬ ((ℓ : ℤ) ∣ X ∧ (ℓ : ℤ) ∣ Y)) :
    (ℓ : ℤ) ^ n ∣ X ∨ (ℓ : ℤ) ^ n ∣ Y := by
  have hirr : Irreducible (ℓ : ℤ) := (Nat.prime_iff_prime_int.mp hℓ).irreducible
  by_cases hX : (ℓ : ℤ) ∣ X
  · have hY : ¬ (ℓ : ℤ) ∣ Y := fun hY => hboth ⟨hX, hY⟩
    exact Or.inl ((hirr.coprime_iff_not_dvd.2 hY).pow_left.dvd_of_dvd_mul_right h)
  · exact Or.inr ((hirr.coprime_iff_not_dvd.2 hX).pow_left.dvd_of_dvd_mul_left h)

/-- Uniqueness of the primitive representation `a² + b² = ℓⁿ`, `a > b > 0`, for an odd
prime `ℓ`. -/
theorem primitive_rep_unique {ℓ n a b c d : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (h1 : a ^ 2 + b ^ 2 = ℓ ^ n) (h2 : c ^ 2 + d ^ 2 = ℓ ^ n)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (hba : b < a) (hdc : d < c) (hb : 0 < b) (hd : 0 < d) : a = c ∧ b = d := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h1
    have : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
    have : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have na : ¬ ℓ ∣ a := not_dvd_of_coprime_sq_add_sq hℓ hn h1 hab
  have nd : ¬ ℓ ∣ d := not_dvd_of_coprime_sq_add_sq hℓ hn (by rw [add_comm]; exact h2) hcd.symm
  have H1 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (ℓ : ℤ) ^ n := by exact_mod_cast h1
  have H2 : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (ℓ : ℤ) ^ n := by exact_mod_cast h2
  have hL : (0 : ℤ) < (ℓ : ℤ) ^ n := pow_pos (by exact_mod_cast hℓ.pos) n
  have ha0 : (0 : ℤ) < a := by exact_mod_cast (show 0 < a by omega)
  have hc0 : (0 : ℤ) < c := by exact_mod_cast (show 0 < c by omega)
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hd0 : (0 : ℤ) < d := by exact_mod_cast hd
  have hba' : (b : ℤ) < a := by exact_mod_cast hba
  have hdc' : (d : ℤ) < c := by exact_mod_cast hdc
  have key : ((a : ℤ) * d - b * c) * ((a : ℤ) * d + b * c) = ((a : ℤ) ^ 2 - c ^ 2) * (ℓ : ℤ) ^ n := by
    linear_combination (a : ℤ) ^ 2 * H2 - (c : ℤ) ^ 2 * H1
  have hdvd : (ℓ : ℤ) ^ n ∣ ((a : ℤ) * d - b * c) * ((a : ℤ) * d + b * c) :=
    ⟨(a : ℤ) ^ 2 - c ^ 2, by rw [key]; ring⟩
  have hprime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hboth : ¬ ((ℓ : ℤ) ∣ (a : ℤ) * d - b * c ∧ (ℓ : ℤ) ∣ (a : ℤ) * d + b * c) := by
    rintro ⟨hX, hY⟩
    have h2ad : (ℓ : ℤ) ∣ 2 * (a : ℤ) * d := by
      have := dvd_add hX hY
      rwa [show (a : ℤ) * d - b * c + ((a : ℤ) * d + b * c) = 2 * a * d by ring] at this
    rcases hprime.dvd_or_dvd h2ad with h | h
    · rcases hprime.dvd_or_dvd h with h | h
      · have h2 : ℓ ∣ 2 := by exact_mod_cast h
        have := Nat.le_of_dvd (by norm_num) h2
        have := hℓ.two_le
        omega
      · exact na (by exact_mod_cast h)
    · exact nd (by exact_mod_cast h)
  rcases int_prime_pow_dvd_of_dvd_mul hℓ hdvd hboth with hX | hY
  · -- `ℓⁿ ∣ ad - bc` and `|ad - bc| < ℓⁿ`, so `ad = bc`
    have hsum : ((a : ℤ) * d - b * c) ^ 2 + ((a : ℤ) * c + b * d) ^ 2 = ((ℓ : ℤ) ^ n) ^ 2 := by
      linear_combination ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) * H1 + (ℓ : ℤ) ^ n * H2
    have hpos : 0 < (a : ℤ) * c + b * d := by
      have := mul_pos ha0 hc0
      have := mul_pos hb0 hd0
      linarith
    have hlt : |(a : ℤ) * d - b * c| < (ℓ : ℤ) ^ n := by
      have := pow_pos hpos 2
      exact abs_lt_of_sq_lt_sq (by linarith) hL.le
    have hX0 := Int.eq_zero_of_abs_lt_dvd hX hlt
    have had : a * d = b * c := by
      have : (a : ℤ) * d = b * c := by linarith
      exact_mod_cast this
    have hac : a ∣ c := hab.dvd_of_dvd_mul_right ⟨d, by rw [mul_comm c b, ← had]⟩
    have hca : c ∣ a := hcd.dvd_of_dvd_mul_right ⟨b, by rw [had, mul_comm]⟩
    have hac' : a = c := Nat.dvd_antisymm hac hca
    subst hac'
    refine ⟨rfl, ?_⟩
    have : a * d = a * b := by rw [had, mul_comm]
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
  · -- `ℓⁿ ∣ ad + bc` forces `ac = bd`, impossible for `a > b`, `c > d`
    exfalso
    obtain ⟨k, hk⟩ := hY
    have hsum : ((a : ℤ) * d + b * c) ^ 2 + ((a : ℤ) * c - b * d) ^ 2 = ((ℓ : ℤ) ^ n) ^ 2 := by
      linear_combination ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) * H1 + (ℓ : ℤ) ^ n * H2
    have hYpos : 0 < (a : ℤ) * d + b * c := by
      have := mul_pos ha0 hd0
      have := mul_pos hb0 hc0
      linarith
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk0' : k ≤ 0 := by omega
      have := mul_nonpos_of_nonneg_of_nonpos hL.le hk0'
      linarith
    have hYL : (ℓ : ℤ) ^ n ≤ (a : ℤ) * d + b * c := by
      have := mul_le_mul_of_nonneg_left hk1 hL.le
      rw [hk]
      linarith
    have hY2 := pow_le_pow_left₀ hL.le hYL 2
    have hz : ((a : ℤ) * c - b * d) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hz' : (a : ℤ) * c - b * d = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hz
    have : (b : ℤ) * d < a * c := mul_lt_mul'' hba' hdc' hb0.le hd0.le
    linarith

/-! ## Valuations of the elements of `T(ℓᵏ)` -/

/-- `lem:val`, in the form needed: an element of `T(ℓᵏ)` is `ℓ^{2j} p₁ q₁` with
`(p₁, q₁)` a primitive representation of `ℓ^{2(k-j)}` and `ℓ ∤ p₁ q₁`. -/
theorem InT.decomp {ℓ k n : ℕ} (hℓ : ℓ.Prime) (h : InT (ℓ ^ k) n) :
    ∃ j p₁ q₁ : ℕ, j < k ∧ n = ℓ ^ (2 * j) * (p₁ * q₁) ∧ Nat.Coprime p₁ q₁ ∧
      p₁ ^ 2 + q₁ ^ 2 = ℓ ^ (2 * (k - j)) ∧ q₁ < p₁ ∧ 0 < q₁ ∧ ¬ ℓ ∣ p₁ * q₁ := by
  obtain ⟨p, q, hqp, hq, hpq, rfl⟩ := h
  obtain ⟨p₁, q₁, hco, hp, hq'⟩ := Nat.exists_coprime p q
  have hg0 : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right p hq
  generalize Nat.gcd p q = g at hp hq' hg0
  subst hp hq'
  have hq₁ : 0 < q₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have hlt : q₁ < p₁ := Nat.lt_of_mul_lt_mul_right hqp
  have hgk : g ∣ ℓ ^ k := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero]
    exact ⟨p₁ ^ 2 + q₁ ^ 2, by rw [← hpq]; ring⟩
  obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow hℓ).mp hgk
  have heq : p₁ ^ 2 + q₁ ^ 2 = ℓ ^ (2 * (k - j)) := by
    have e1 : (p₁ ^ 2 + q₁ ^ 2) * ℓ ^ (2 * j) = ℓ ^ (2 * (k - j)) * ℓ ^ (2 * j) := by
      rw [← pow_add, show 2 * (k - j) + 2 * j = 2 * k by omega]
      have : (p₁ ^ 2 + q₁ ^ 2) * (ℓ ^ j) ^ 2 = (ℓ ^ k) ^ 2 := by rw [← hpq]; ring
      rw [← pow_mul, ← pow_mul, mul_comm j 2, mul_comm k 2] at this
      exact this
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.pos _) e1
  have hjk' : j < k := by
    rcases Nat.lt_or_ge j k with h | h
    · exact h
    · exfalso
      rw [show k - j = 0 by omega, mul_zero, pow_zero] at heq
      have : 1 ≤ q₁ ^ 2 := Nat.one_le_pow _ _ hq₁
      have : 1 ≤ p₁ ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
  have hne : 2 * (k - j) ≠ 0 := by omega
  refine ⟨j, p₁, q₁, hjk', by ring, hco, heq, hlt, hq₁, fun hd => ?_⟩
  rcases (Nat.Prime.dvd_mul hℓ).mp hd with h | h
  · exact not_dvd_of_coprime_sq_add_sq hℓ hne heq hco h
  · exact not_dvd_of_coprime_sq_add_sq hℓ hne (by rw [add_comm]; exact heq) hco.symm h

/-- Every element of `T(ℓᵏ)` has an even exact exponent. -/
theorem InT.exists_exactPow {ℓ k n : ℕ} (hℓ : ℓ.Prime) (h : InT (ℓ ^ k) n) :
    ∃ j, ExactPow ℓ (2 * j) n := by
  obtain ⟨j, p₁, q₁, -, rfl, -, -, -, -, hnd⟩ := h.decomp hℓ
  exact ⟨j, exactPow_mul hℓ.pos hnd⟩

/-- Key fact: for an odd prime `ℓ`, two elements of `T(ℓᵏ)` with the same exact
`ℓ`-exponent are equal. -/
theorem InT.eq_of_exactPow {ℓ k n n' e : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (h : InT (ℓ ^ k) n) (h' : InT (ℓ ^ k) n') (he : ExactPow ℓ e n)
    (he' : ExactPow ℓ e n') : n = n' := by
  obtain ⟨j, p₁, q₁, -, rfl, hco, heq, hlt, hq, hnd⟩ := h.decomp hℓ
  obtain ⟨j', p₂, q₂, -, rfl, hco', heq', hlt', hq', hnd'⟩ := h'.decomp hℓ
  have e1 := he.unique (exactPow_mul hℓ.pos hnd)
  have e2 := he'.unique (exactPow_mul hℓ.pos hnd')
  obtain rfl : j = j' := by omega
  obtain ⟨rfl, rfl⟩ := primitive_rep_unique hℓ hodd heq heq' hco hco' hlt hlt' hq hq'
  rfl

/-! ## `thm:primepower` -/

/-- The ultrametric argument: for an odd prime `ℓ`, no three distinct elements
`a, b, c` of `T(ℓᵏ)` satisfy `a + b = c`, `a + 2b = c` or `a + c = 2b`. -/
theorem no_three {ℓ k a b c : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2)
    (ha : InT (ℓ ^ k) a) (hb : InT (ℓ ^ k) b) (hc : InT (ℓ ^ k) c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : a + b = c ∨ a + 2 * b = c ∨ a + c = 2 * b) : False := by
  obtain ⟨ea, hea⟩ := ha.exists_exactPow hℓ
  obtain ⟨eb, heb⟩ := hb.exists_exactPow hℓ
  obtain ⟨ec, hec⟩ := hc.exists_exactPow hℓ
  have dist : ∀ {x y ex ey}, InT (ℓ ^ k) x → InT (ℓ ^ k) y → ExactPow ℓ ex x →
      ExactPow ℓ ey y → x ≠ y → ex ≠ ey := by
    rintro x y ex ey hx hy hex hey hxy rfl
    exact hxy (hx.eq_of_exactPow hℓ hodd hy hex hey)
  have hab' := dist ha hb hea heb hab
  have hac' := dist ha hc hea hec hac
  have hbc' := dist hb hc heb hec hbc
  rcases h with h | h | h
  · rcases hea.of_add heb hec hab' h with h | h <;> omega
  · rcases hea.of_add (heb.two_mul hℓ hodd) hec hab' h with h | h <;> omega
  · rcases hea.of_add hec (heb.two_mul hℓ hodd) hac' h with h | h <;> omega

/-- `T(2ᵏ)` is empty. -/
theorem not_InT_two_pow (k n : ℕ) : ¬ InT (2 ^ k) n := by
  rintro ⟨p, q, hqp, hq, hpq, -⟩
  induction k generalizing p q with
  | zero =>
    rw [pow_zero, one_pow] at hpq
    have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  | succ k ih =>
    have h4 : p ^ 2 + q ^ 2 = 4 * (2 ^ k) ^ 2 := by rw [hpq]; ring
    rcases Nat.even_or_odd' p with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' q with ⟨b, rfl | rfl⟩
    · exact ih a b (by omega) (by omega) (by nlinarith)
    all_goals ring_nf at h4; omega

/-- `thm:primepower`, main part: if `E` is a prime power, there is no magic square of
nine distinct positive squares with centre `E²`. -/
theorem no_magic_square_prime_power {ℓ k : ℕ} (hℓ : ℓ.Prime) :
    ¬ ∃ m, IsMagicSquareOfSquares m ∧ m 1 1 = (ℓ ^ k) ^ 2 := by
  intro hex
  obtain ⟨r, s, hr, hs, hrs, h1, h2, h3, -⟩ := (main _).1 hex
  by_cases h2' : ℓ = 2
  · subst h2'
    exact not_InT_two_pow k s h1
  · exact no_three hℓ h2' h1 h2 h3 (Ne.symm hrs) (by omega) (by omega) (Or.inl (by ring))

/-- `thm:primepower`, first sentence: for `E` a prime power and `r, s > 0`, none of
`{s, r, r+s}`, `{s, r+s, r+2s}`, `{s, r, r+2s}`, `{r, r+s, r+2s}` (three distinct
numbers) lies in `T(E)`. -/
theorem primepower_no_three_sets {ℓ k r s : ℕ} (hℓ : ℓ.Prime) (hr : 0 < r) (hs : 0 < s) :
    ¬ (InT (ℓ ^ k) s ∧ InT (ℓ ^ k) r ∧ InT (ℓ ^ k) (r + s) ∧ r ≠ s) ∧
    ¬ (InT (ℓ ^ k) s ∧ InT (ℓ ^ k) (r + s) ∧ InT (ℓ ^ k) (r + 2 * s)) ∧
    ¬ (InT (ℓ ^ k) s ∧ InT (ℓ ^ k) r ∧ InT (ℓ ^ k) (r + 2 * s) ∧ r ≠ s) ∧
    ¬ (InT (ℓ ^ k) r ∧ InT (ℓ ^ k) (r + s) ∧ InT (ℓ ^ k) (r + 2 * s)) := by
  by_cases h2 : ℓ = 2
  · subst h2
    exact ⟨fun h => not_InT_two_pow k s h.1, fun h => not_InT_two_pow k s h.1,
      fun h => not_InT_two_pow k s h.1, fun h => not_InT_two_pow k r h.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2', h3, hrs⟩
    exact no_three hℓ h2 h1 h2' h3 (Ne.symm hrs) (by omega) (by omega) (Or.inl (by ring))
  · rintro ⟨h1, h2', h3⟩
    exact no_three hℓ h2 h1 h2' h3 (by omega) (by omega) (by omega) (Or.inl (by ring))
  · rintro ⟨h1, h2', h3, hrs⟩
    exact no_three hℓ h2 h2' h1 h3 hrs (by omega) (by omega) (Or.inr (Or.inl rfl))
  · rintro ⟨h1, h2', h3⟩
    exact no_three hℓ h2 h1 h2' h3 (by omega) (by omega) (by omega) (Or.inr (Or.inr (by ring)))

/-! ## `cor:twoprimes` -/

/-- `cor:twoprimes`, first part: the centre root `E` of a magic square of squares has
at least two distinct prime factors. -/
theorem centre_two_primes {m : Fin 3 → Fin 3 → ℕ} {E : ℕ} (hm : IsMagicSquareOfSquares m)
    (hc : m 1 1 = E ^ 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ E ∧ q ∣ E := by
  have hE0 : E ≠ 0 := by
    rintro rfl
    have := (hm.2.1 1 1).1
    simp [hc] at this
  by_cases hE1 : E = 1
  · subst hE1
    exact absurd ⟨m, hm, by rw [hc, one_pow, pow_zero, one_pow]⟩
      (no_magic_square_prime_power (k := 0) Nat.prime_two)
  have hp := Nat.minFac_prime hE1
  by_contra hcon
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ E → d = E.minFac := fun {d} hd hdE => by
    by_contra hne
    exact hcon ⟨d, E.minFac, hd, hp, hne, hdE, Nat.minFac_dvd E⟩
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hE0 huniq
  exact no_magic_square_prime_power (k := E.primeFactorsList.length) hp
    ⟨m, hm, by rw [hc, ← hpow]⟩

theorem prime_mod_four_ge_five {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) : 5 ≤ p := by
  have := hp.two_le
  omega

theorem prod_ge_65 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp1 : p % 4 = 1)
    (hq1 : q % 4 = 1) (hpq : p < q) : 65 ≤ p * q := by
  have h5 := prime_mod_four_ge_five hp hp1
  have h9 : q ≠ 9 := by rintro rfl; norm_num at hq
  have h13 : 13 ≤ q := by omega
  nlinarith

/-- `cor:twoprimes`, second part: for a primitive magic square of squares both
primes are `≡ 1 (mod 4)`, so the centre root is at least `5 · 13 = 65`. -/
theorem centre_ge_65 {m : Fin 3 → Fin 3 → ℕ} {E : ℕ} (hm : IsMagicSquareOfSquares m)
    (hprim : IsPrimitive m) (hc : m 1 1 = E ^ 2) : 65 ≤ E := by
  obtain ⟨p, q, hp, hq, hpq, hpE, hqE⟩ := centre_two_primes hm hc
  have hp1 := prime_factor_mod_four hm hprim hc hp hpE
  have hq1 := prime_factor_mod_four hm hprim hc hq hqE
  have hE0 : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · subst h
      have := (hm.2.1 1 1).1
      simp [hc] at this
    · exact h
  have hdvd : p * q ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq) hpE hqE
  have hle := Nat.le_of_dvd hE0 hdvd
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · have := prod_ge_65 hp hq hp1 hq1 h
    omega
  · have := prod_ge_65 hq hp hq1 hp1 h
    rw [mul_comm] at this
    omega

/-- The open problem restated with `cor:twoprimes`: a solution of the
formal-conjectures statement has a centre `E²` whose root `E` has two distinct
prime factors. -/
theorem formalConjectures_centre_not_prime_power :
    FormalConjecturesStatement →
      ∃ m E, IsMagicSquareOfSquares m ∧ m 1 1 = E ^ 2 ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ E ∧ q ∣ E := by
  rw [formalConjectures_iff]
  rintro ⟨m, hm⟩
  obtain ⟨E, hE⟩ := (hm.2.1 1 1).2
  have hc : m 1 1 = E ^ 2 := by rw [hE, sq]
  exact ⟨m, E, hm, hc, centre_two_primes hm hc⟩

end MagicSquares
