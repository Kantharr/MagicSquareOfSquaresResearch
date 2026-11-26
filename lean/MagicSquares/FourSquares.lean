import MagicSquares.DropRS

/-!
# Fermat's theorem: no four distinct squares in arithmetic progression

The proof follows the descent of van der Poorten (*Fermat's four squares theorem*,
arXiv:0712.3850), with the steps he leaves to the reader filled in.

**Descent** (`no_Q`). Call `(A, D)` *bad* if `A > 0`, `D` is odd, `gcd(A, D) = 1` and both
`4A² + D²` and `16A² + D²` are squares. Parametrizing the two primitive Pythagorean triples
`(D, 2A, ·)` and `(D, 4A, ·)` gives `A = mn = wo` with `D = m² - n² = ±(4w² - o²)`.
Splitting `m = αβ`, `n = γδ`, `w = αγ`, `o = βδ`, the two signs give
`β²(α² + δ²) = γ²(4α² + δ²)` or `δ²(γ² + β²) = α²(4γ² + β²)`; then (`key_split`) the
bracketed sums are the squares `γ², β²` (resp. `α², δ²`), and `(α/2, δ)` (resp. `(γ/2, β)`)
is a smaller bad pair.

**Reduction** (`fermatFourSquaresAP`). A counterexample with least common difference
`r > 0` has `gcd(a, b) = 1`; then all four roots are odd and `r = 4n` with `8 ∣ r`. With
`x = a² + 6n`, `(abcd, 16n², x² - 20n²)` is a primitive Pythagorean triple; its parameters
are `4u` and `v` with `uv = 4n²`, so `u = 4A²`, `v = D²`, and `x² = (4u + v)(u + v)` makes
`(A, D)` bad.
-/

namespace MagicSquares

/-! ## Small lemmas -/

theorem sq_of_coprime_mul {u v w : ℕ} (h : Nat.Coprime u v) (huv : u * v = w ^ 2) :
    ∃ s, u = s ^ 2 := by
  apply exists_eq_pow_of_mul_eq_pow _ huv
  rw [Nat.isUnit_iff]
  exact h.gcd_eq_one

theorem sq_mod_four (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h := Nat.mod_lt x (show 4 > 0 by norm_num)
  rw [Nat.pow_mod]
  interval_cases hx : x % 4 <;> simp

theorem odd_sq_mod_eight {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h := Nat.mod_lt x (show 8 > 0 by norm_num)
  rw [Nat.pow_mod]
  interval_cases hx8 : x % 8 <;> omega

theorem three_dvd_of_sq_add_sq {x y : ℕ} (h : 3 ∣ x ^ 2 + y ^ 2) : 3 ∣ x ∧ 3 ∣ y := by
  have hx := Nat.mod_lt x (show 3 > 0 by norm_num)
  have hy := Nat.mod_lt y (show 3 > 0 by norm_num)
  have h' : (x ^ 2 + y ^ 2) % 3 = 0 := by omega
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod y] at h'
  interval_cases hx' : x % 3 <;> interval_cases hy' : y % 3 <;> omega

/-- The key step: from `e²(g² + h²) = f²(4g² + h²)` with `gcd(e, f) = gcd(g, h) = 1`
conclude `g² + h² = f²` and `4g² + h² = e²`. -/
theorem key_split {e f g h : ℕ} (hef : Nat.Coprime e f) (hgh : Nat.Coprime g h)
    (hf0 : 0 < f)
    (heq : e ^ 2 * (g ^ 2 + h ^ 2) = f ^ 2 * (4 * g ^ 2 + h ^ 2)) :
    g ^ 2 + h ^ 2 = f ^ 2 ∧ 4 * g ^ 2 + h ^ 2 = e ^ 2 := by
  -- `f² ∣ g² + h²`
  have hdvd : f ^ 2 ∣ g ^ 2 + h ^ 2 :=
    (Nat.Coprime.pow 2 2 hef.symm).dvd_of_dvd_mul_left ⟨_, heq⟩
  obtain ⟨k, hk⟩ := hdvd
  have hf2 : 0 < f ^ 2 := pow_pos hf0 2
  have h4 : 4 * g ^ 2 + h ^ 2 = e ^ 2 * k := by
    have : f ^ 2 * (4 * g ^ 2 + h ^ 2) = f ^ 2 * (e ^ 2 * k) := by
      rw [← heq, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hf2 this
  -- `k ∣ 3`
  have hk1 : k ∣ g ^ 2 + h ^ 2 := ⟨f ^ 2, by rw [hk]; ring⟩
  have hk2 : k ∣ 4 * g ^ 2 + h ^ 2 := ⟨e ^ 2, by rw [h4]; ring⟩
  have hk3g : k ∣ 3 * g ^ 2 := by
    have := Nat.dvd_sub hk2 hk1
    rwa [show 4 * g ^ 2 + h ^ 2 - (g ^ 2 + h ^ 2) = 3 * g ^ 2 by omega] at this
  have hk3h : k ∣ 3 * h ^ 2 := by
    have := Nat.dvd_sub (Dvd.dvd.mul_left hk1 4) hk2
    rwa [show 4 * (g ^ 2 + h ^ 2) - (4 * g ^ 2 + h ^ 2) = 3 * h ^ 2 by omega] at this
  have hk3 : k ∣ 3 := by
    have := Nat.dvd_gcd hk3g hk3h
    rwa [Nat.gcd_mul_left, (Nat.Coprime.pow 2 2 hgh).gcd_eq_one, mul_one] at this
  rcases (Nat.dvd_prime Nat.prime_three).mp hk3 with rfl | rfl
  · exact ⟨by rw [hk, mul_one], by rw [h4, mul_one]⟩
  · exfalso
    obtain ⟨h3g, h3h⟩ := three_dvd_of_sq_add_sq ⟨f ^ 2, by rw [hk]; ring⟩
    have := Nat.dvd_gcd h3g h3h
    rw [hgh.gcd_eq_one] at this
    omega

/-! ## Parametrizing the primitive triples `D² + (2L)² = S²` -/

/-- For odd `D` prime to `L > 0`, a solution of `D² + (2L)² = S²` has the form
`L = mn`, `D = m² - n²` with `gcd(m, n) = 1` and `m, n` of opposite parity. -/
theorem pyth_param {D L S : ℕ} (hD : D % 2 = 1) (hcop : Nat.Coprime D L) (hL : 0 < L)
    (h : D ^ 2 + (2 * L) ^ 2 = S ^ 2) :
    ∃ m n : ℕ, m * n = L ∧ (D : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 ∧ Nat.Coprime m n ∧
      (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) := by
  have hcop2 : Nat.Coprime D (2 * L) :=
    Nat.Coprime.mul_right ((Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))) hcop
  have hS : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  have hpt : PythagoreanTriple (D : ℤ) (2 * L) S := by
    unfold PythagoreanTriple
    have : ((D ^ 2 + (2 * L) ^ 2 : ℕ) : ℤ) = ((S ^ 2 : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linear_combination this
  obtain ⟨m, n, hDm, hLm, -, hgcd, hpar, hm0⟩ :=
    PythagoreanTriple.coprime_classification' hpt
      (by have h1 : Int.gcd (D : ℤ) ((2 * L : ℕ) : ℤ) = 1 := by
            rw [Int.gcd_natCast_natCast]; exact hcop2
          simpa using h1)
      (by omega) (by exact_mod_cast hS)
  have hmn : m * n = L := by linarith
  have hLz : (0 : ℤ) < L := by exact_mod_cast hL
  have hmpos : 0 < m := by
    rcases lt_or_eq_of_le hm0 with h | h
    · exact h
    · rw [← h] at hmn; simp at hmn; omega
  have hnpos : 0 < n := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hm0 (not_lt.mp hn)
    linarith
  have em : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0
  have en : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hnpos.le
  refine ⟨m.natAbs, n.natAbs, ?_, ?_, hgcd, ?_⟩
  · have : ((m.natAbs * n.natAbs : ℕ) : ℤ) = L := by rw [Nat.cast_mul, em, en, hmn]
    exact_mod_cast this
  · rw [em, en]; exact hDm
  · omega

/-! ## The descent -/

/-- A bad pair: `A > 0`, `D` odd, `gcd(A, D) = 1`, and `4A² + D²`, `16A² + D²` squares. -/
def BadPair (A D : ℕ) : Prop :=
  0 < A ∧ D % 2 = 1 ∧ Nat.Coprime A D ∧ (∃ S, 4 * A ^ 2 + D ^ 2 = S ^ 2) ∧
    (∃ T, 16 * A ^ 2 + D ^ 2 = T ^ 2)

theorem odd_of_mul_odd {x y : ℕ} (h : (x * y) % 2 = 1) : x % 2 = 1 ∧ y % 2 = 1 := by
  rw [Nat.mul_mod] at h
  have hx := Nat.mod_lt x (show 2 > 0 by norm_num)
  have hy := Nat.mod_lt y (show 2 > 0 by norm_num)
  interval_cases hx' : x % 2 <;> interval_cases hy' : y % 2 <;> omega

/-- There is no bad pair (descent on `A`). -/
theorem no_bad : ∀ A D : ℕ, ¬ BadPair A D := by
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ih =>
  rintro D ⟨hA, hD, hcop, ⟨S, hS⟩, ⟨T, hT⟩⟩
  -- the two triples
  obtain ⟨m, n, hmn, hD1, hcmn, -⟩ :=
    pyth_param (L := A) (S := S) hD hcop.symm hA (by rw [← hS]; ring)
  have hcop2 : Nat.Coprime D (2 * A) :=
    Nat.Coprime.mul_right ((Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))) hcop.symm
  obtain ⟨m', n', hmn', hD2, -, hpar2⟩ :=
    pyth_param (L := 2 * A) (S := T) hD hcop2 (by omega) (by rw [← hT]; ring)
  -- `m'n' = 2A`: the even one of `m', n'` is `2w`, the odd one is `o`
  obtain ⟨w, o, hwo, ho, hsign⟩ : ∃ w o : ℕ, w * o = A ∧ o % 2 = 1 ∧
      ((D : ℤ) = 4 * (w : ℤ) ^ 2 - (o : ℤ) ^ 2 ∨ (D : ℤ) = (o : ℤ) ^ 2 - 4 * (w : ℤ) ^ 2) := by
    rcases hpar2 with ⟨he, hodd⟩ | ⟨hodd, he⟩
    · obtain ⟨w, rfl⟩ : ∃ w, m' = 2 * w := ⟨m' / 2, by omega⟩
      refine ⟨w, n', by rw [mul_assoc] at hmn'; omega, hodd, Or.inl ?_⟩
      rw [hD2]; push_cast; ring
    · obtain ⟨w, rfl⟩ : ∃ w, n' = 2 * w := ⟨n' / 2, by omega⟩
      refine ⟨w, m', by rw [mul_comm, mul_assoc] at hmn'; omega, hodd, Or.inr ?_⟩
      rw [hD2]; push_cast; ring
  -- split `m n = w o`
  have hmdvd : m ∣ w * o := ⟨n, by rw [hwo, hmn]⟩
  obtain ⟨α, β, ⟨γ, rfl⟩, ⟨δ, rfl⟩, rfl⟩ := Nat.dvd_mul.mp hmdvd
  have hApos : 0 < α * γ * (β * δ) := by rw [hwo]; exact hA
  have hα : 0 < α := Nat.pos_of_ne_zero (by rintro rfl; simp at hApos)
  have hβ : 0 < β := Nat.pos_of_ne_zero (by rintro rfl; simp at hApos)
  have hγ : 0 < γ := Nat.pos_of_ne_zero (by rintro rfl; simp at hApos)
  have hδ : 0 < δ := Nat.pos_of_ne_zero (by rintro rfl; simp at hApos)
  have hn : n = γ * δ := by
    have : α * β * n = α * β * (γ * δ) := by rw [hmn, ← hwo]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hα hβ) this
  subst hn
  have hαδ : Nat.Coprime α δ :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left δ γ)
      (Nat.Coprime.coprime_dvd_left (dvd_mul_right α β) hcmn)
  have hβγ : Nat.Coprime β γ :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right γ δ)
      (Nat.Coprime.coprime_dvd_left (dvd_mul_left β α) hcmn)
  obtain ⟨hβo, hδo⟩ := odd_of_mul_odd ho
  have hA2 : ∀ t, 2 * t ∣ A → t < A := fun t ht => by
    have := Nat.le_of_dvd hA ht
    have : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp at ht; omega
      · exact h0
    omega
  push_cast at hD1 hsign
  rcases hsign with hs | hs
  · -- `β²(α² + δ²) = γ²(4α² + δ²)`
    have heq : β ^ 2 * (α ^ 2 + δ ^ 2) = γ ^ 2 * (4 * α ^ 2 + δ ^ 2) := by
      have : ((β ^ 2 * (α ^ 2 + δ ^ 2) : ℕ) : ℤ) = ((γ ^ 2 * (4 * α ^ 2 + δ ^ 2) : ℕ) : ℤ) := by
        push_cast; linear_combination hs - hD1
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := key_split hβγ hαδ hγ heq
    -- `α` is even
    have hαe : α % 2 = 0 := by
      by_contra hc
      have := odd_sq_mod_eight (show α % 2 = 1 by omega)
      have := odd_sq_mod_eight hδo
      have := sq_mod_four γ
      omega
    obtain ⟨a, rfl⟩ : ∃ a, α = 2 * a := ⟨α / 2, by omega⟩
    have ha : 0 < a := by omega
    exact ih a (hA2 a ⟨γ * (β * δ), by rw [← hwo]; ring⟩) δ
      ⟨ha, hδo, Nat.Coprime.coprime_dvd_left (dvd_mul_left a 2) hαδ,
        ⟨γ, by rw [← h1]; ring⟩, ⟨β, by rw [← h2]; ring⟩⟩
  · -- `δ²(γ² + β²) = α²(4γ² + β²)`
    have heq : δ ^ 2 * (γ ^ 2 + β ^ 2) = α ^ 2 * (4 * γ ^ 2 + β ^ 2) := by
      have : ((δ ^ 2 * (γ ^ 2 + β ^ 2) : ℕ) : ℤ) = ((α ^ 2 * (4 * γ ^ 2 + β ^ 2) : ℕ) : ℤ) := by
        push_cast; linear_combination hD1 - hs
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := key_split hαδ.symm hβγ.symm hα heq
    -- `γ` is even
    have hγe : γ % 2 = 0 := by
      by_contra hc
      have := odd_sq_mod_eight (show γ % 2 = 1 by omega)
      have := odd_sq_mod_eight hβo
      have := sq_mod_four α
      omega
    obtain ⟨c, rfl⟩ : ∃ c, γ = 2 * c := ⟨γ / 2, by omega⟩
    have hc : 0 < c := by omega
    exact ih c (hA2 c ⟨α * (β * δ), by rw [← hwo]; ring⟩) β
      ⟨hc, hβo, Nat.Coprime.coprime_dvd_left (dvd_mul_left c 2) hβγ.symm,
        ⟨α, by rw [← h1]; ring⟩, ⟨δ, by rw [← h2]; ring⟩⟩

/-! ## The reduction to a bad pair -/

/-- Four squares `a², b², c², d²` in arithmetic progression with difference `r > 0` and
`gcd(a, b) = 1` give a bad pair. -/
theorem badPair_of_fourSquares {a b c d r : ℕ} (hr : 0 < r) (hg : Nat.gcd a b = 1)
    (hb : b ^ 2 = a ^ 2 + r) (hc : c ^ 2 = a ^ 2 + 2 * r) (hd : d ^ 2 = a ^ 2 + 3 * r) :
    ∃ A D, BadPair A D := by
  -- parity: `r` is even and `a, b, c, d` are odd
  have ha4 := sq_mod_four a
  have hb4 := sq_mod_four b
  have hc4 := sq_mod_four c
  have hd4 := sq_mod_four d
  have hr2 : r % 2 = 0 := by omega
  have ha2 : a % 2 = 1 := by
    by_contra h
    have h2a : 2 ∣ a := by omega
    have h2b : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow
      (show 2 ∣ b ^ 2 by have := dvd_pow h2a two_ne_zero; omega)
    have := Nat.dvd_gcd h2a h2b
    rw [hg] at this
    omega
  have ha8 := odd_sq_mod_eight ha2
  have hodd : ∀ x : ℕ, x ^ 2 % 2 = 1 → x % 2 = 1 := fun x hx => by
    by_contra h
    have : 2 ∣ x := by omega
    have := dvd_pow this two_ne_zero
    omega
  have hb2 : b % 2 = 1 := hodd b (by omega)
  have hc2 : c % 2 = 1 := hodd c (by omega)
  have hd2 : d % 2 = 1 := hodd d (by omega)
  have hb8 := odd_sq_mod_eight hb2
  -- `r = 4n`
  obtain ⟨n, rfl⟩ : ∃ n, r = 4 * n := ⟨r / 4, by omega⟩
  have hn : 0 < n := by omega
  -- every prime dividing `n` and one of `a, b, c, d` divides `gcd(a, b) = 1`
  have hpa : ∀ p, p.Prime → p ∣ n → p ∣ a → False := fun p hp hpn hpa => by
    have h1 : p ∣ b ^ 2 := by
      rw [hb]; exact dvd_add (dvd_pow hpa two_ne_zero) (Dvd.dvd.mul_left hpn 4)
    have := Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow h1)
    rw [hg] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hlift : ∀ p x k, p.Prime → p ∣ n → p ∣ x → x ^ 2 = a ^ 2 + k * (4 * n) → False :=
    fun p x k hp hpn hpx hx => by
      have h1 : p ∣ a ^ 2 + k * (4 * n) := by rw [← hx]; exact dvd_pow hpx two_ne_zero
      have h2 : p ∣ a ^ 2 := (Nat.dvd_add_left (Dvd.dvd.mul_left
        (Dvd.dvd.mul_left hpn 4) k)).mp h1
      exact hpa p hp hpn (hp.dvd_of_dvd_pow h2)
  have hcopn : ∀ x k, x ^ 2 = a ^ 2 + k * (4 * n) → Nat.Coprime x n := fun x k hx =>
    Nat.coprime_of_dvd (fun p hp hpx hpn => hlift p x k hp hpn hpx hx)
  have hY : Nat.Coprime (a * b * c * d) n :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (hcopn a 0 (by omega)) (hcopn b 1 (by omega)))
      (hcopn c 2 (by omega))) (hcopn d 3 (by omega))
  have hYodd : (a * b * c * d) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod (a * b), Nat.mul_mod a, ha2, hb2, hc2, hd2]
  have hY16 : Nat.Coprime (a * b * c * d) (16 * n ^ 2) := by
    have h2 : Nat.Coprime (a * b * c * d) 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega) |>.symm
    rw [show 16 * n ^ 2 = 2 ^ 4 * n ^ 2 by norm_num]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right 4 h2) (Nat.Coprime.pow_right 2 hY)
  -- the primitive triple `(abcd, 16n², x² - 20n²)` with `x = a² + 6n`
  set x : ℕ := a ^ 2 + 6 * n with hx
  have hx20 : 20 * n ^ 2 < x ^ 2 := by
    have : 6 * n < x := by have : 0 < a ^ 2 := pow_pos (by omega) 2; omega
    nlinarith
  have hpt : PythagoreanTriple ((a * b * c * d : ℕ) : ℤ) ((16 * n ^ 2 : ℕ) : ℤ)
      ((x : ℤ) ^ 2 - 20 * (n : ℤ) ^ 2) := by
    unfold PythagoreanTriple
    have eb : ((b : ℤ)) ^ 2 = (x : ℤ) - 2 * n := by
      have : ((b ^ 2 : ℕ) : ℤ) = ((a ^ 2 + 4 * n : ℕ) : ℤ) := by rw [hb]
      push_cast at this; rw [hx]; push_cast; linarith
    have ec : ((c : ℤ)) ^ 2 = (x : ℤ) + 2 * n := by
      have : ((c ^ 2 : ℕ) : ℤ) = ((a ^ 2 + 2 * (4 * n) : ℕ) : ℤ) := by rw [hc]
      push_cast at this; rw [hx]; push_cast; linarith
    have ed : ((d : ℤ)) ^ 2 = (x : ℤ) + 6 * n := by
      have : ((d ^ 2 : ℕ) : ℤ) = ((a ^ 2 + 3 * (4 * n) : ℕ) : ℤ) := by rw [hd]
      push_cast at this; rw [hx]; push_cast; linarith
    have ea : ((a : ℤ)) ^ 2 = (x : ℤ) - 6 * n := by rw [hx]; push_cast; ring
    have e : (((a * b * c * d : ℕ) : ℤ)) * ((a * b * c * d : ℕ) : ℤ) =
        (a : ℤ) ^ 2 * (b : ℤ) ^ 2 * (c : ℤ) ^ 2 * (d : ℤ) ^ 2 := by push_cast; ring
    rw [e, ea, eb, ec, ed]
    push_cast
    ring
  have hZ : (0 : ℤ) < (x : ℤ) ^ 2 - 20 * (n : ℤ) ^ 2 := by
    have : ((20 * n ^ 2 : ℕ) : ℤ) < ((x ^ 2 : ℕ) : ℤ) := by exact_mod_cast hx20
    push_cast at this; linarith
  obtain ⟨m, k, hYm, hmk, hZm, hgcd, hpar, hm0⟩ :=
    PythagoreanTriple.coprime_classification' hpt
      (by rw [Int.gcd_natCast_natCast]; exact hY16) (by omega) hZ
  have hmk' : m * k = 8 * (n : ℤ) ^ 2 := by push_cast at hmk; linarith
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hmpos : 0 < m := by
    rcases lt_or_eq_of_le hm0 with h | h
    · exact h
    · rw [← h] at hmk'; simp at hmk'; nlinarith
  have hkpos : 0 < k := by
    by_contra hk
    have := mul_nonpos_of_nonneg_of_nonpos hm0 (not_lt.mp hk)
    nlinarith
  -- the even parameter is `2u`, the odd one `v`
  obtain ⟨u, v, huv, hv2, hcuv, hZuv⟩ : ∃ u v : ℕ, u * v = 4 * n ^ 2 ∧ v % 2 = 1 ∧
      Nat.Coprime u v ∧ (x : ℤ) ^ 2 - 20 * (n : ℤ) ^ 2 = 4 * (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by
    have em : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0
    have ek : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hkpos.le
    have hcop : Nat.Coprime m.natAbs k.natAbs := hgcd
    rcases hpar with ⟨hme, hko⟩ | ⟨hmo, hke⟩
    · obtain ⟨u, hu⟩ : ∃ u : ℕ, m.natAbs = 2 * u := ⟨m.natAbs / 2, by omega⟩
      refine ⟨u, k.natAbs, ?_, by omega, ?_, ?_⟩
      · have : ((u * k.natAbs : ℕ) : ℤ) = ((4 * n ^ 2 : ℕ) : ℤ) := by
          have hm2 : (m : ℤ) = 2 * u := by rw [← em, hu]; push_cast; ring
          rw [Nat.cast_mul, ek]; push_cast
          rw [hm2] at hmk'; linarith
        exact_mod_cast this
      · rw [hu] at hcop; exact Nat.Coprime.coprime_dvd_left (dvd_mul_left u 2) hcop
      · have : (m : ℤ) = 2 * u := by rw [← em, hu]; push_cast; ring
        rw [hZm, this, ek]; ring
    · obtain ⟨u, hu⟩ : ∃ u : ℕ, k.natAbs = 2 * u := ⟨k.natAbs / 2, by omega⟩
      refine ⟨u, m.natAbs, ?_, by omega, ?_, ?_⟩
      · have : ((u * m.natAbs : ℕ) : ℤ) = ((4 * n ^ 2 : ℕ) : ℤ) := by
          have hk2 : (k : ℤ) = 2 * u := by rw [← ek, hu]; push_cast; ring
          rw [Nat.cast_mul, em]; push_cast
          rw [hk2] at hmk'; linarith
        exact_mod_cast this
      · rw [hu] at hcop; exact Nat.Coprime.coprime_dvd_left (dvd_mul_left u 2) hcop.symm
      · have : (k : ℤ) = 2 * u := by rw [← ek, hu]; push_cast; ring
        rw [hZm, this, em]; ring
  -- `u = U₀²`, `v = D²`
  obtain ⟨U₀, hU₀⟩ := sq_of_coprime_mul hcuv (w := 2 * n) (by rw [huv]; ring)
  obtain ⟨D, hD⟩ := sq_of_coprime_mul hcuv.symm (w := 2 * n) (by rw [mul_comm, huv]; ring)
  -- `4 ∣ u`, so `U₀ = 2A`
  have h4u : 4 ∣ u := by
    have hc4 : Nat.Coprime 4 v := by
      rw [show 4 = 2 ^ 2 by norm_num]
      exact Nat.Coprime.pow_left 2
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
    exact hc4.dvd_of_dvd_mul_right ⟨n ^ 2, by rw [huv]⟩
  have hU2 : U₀ % 2 = 0 := by
    by_contra h
    have := odd_sq_mod_eight (show U₀ % 2 = 1 by omega)
    rw [hU₀] at h4u
    omega
  obtain ⟨A, rfl⟩ : ∃ A, U₀ = 2 * A := ⟨U₀ / 2, by omega⟩
  have hnA : n = A * D := by
    have : (A * D) ^ 2 = n ^ 2 := by
      have : 4 * (A * D) ^ 2 = 4 * n ^ 2 := by rw [← huv, hU₀, hD]; ring
      omega
    exact (Nat.pow_left_injective two_ne_zero this).symm
  have hA : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; simp at hnA; omega)
  have hDo : D % 2 = 1 := by
    by_contra h
    have : 2 ∣ D := by omega
    have := dvd_pow this two_ne_zero
    rw [← hD] at this
    omega
  have hAD : Nat.Coprime A D := by
    have h1 : Nat.Coprime ((2 * A) ^ 2) (D ^ 2) := by rw [← hU₀, ← hD]; exact hcuv
    have h2 : Nat.Coprime (2 * A) D :=
      (Nat.coprime_pow_left_iff two_pos _ _).mp ((Nat.coprime_pow_right_iff two_pos _ _).mp h1)
    exact Nat.Coprime.coprime_dvd_left (dvd_mul_left A 2) h2
  -- `x² = (4u + v)(u + v)` with coprime factors
  have hxx : x ^ 2 = (4 * u + v) * (u + v) := by
    have : ((x ^ 2 : ℕ) : ℤ) = (((4 * u + v) * (u + v) : ℕ) : ℤ) := by
      push_cast
      have huv' : (u : ℤ) * v = 4 * (n : ℤ) ^ 2 := by exact_mod_cast huv
      linear_combination hZuv - 5 * huv'
    exact_mod_cast this
  have hcop3 : Nat.Coprime (4 * u + v) (u + v) := by
    have g1 : Nat.gcd (4 * u + v) (u + v) ∣ 3 * u := by
      have := Nat.dvd_sub (Nat.gcd_dvd_left (4 * u + v) (u + v))
        (Nat.gcd_dvd_right (4 * u + v) (u + v))
      rwa [show 4 * u + v - (u + v) = 3 * u by omega] at this
    have g2 : Nat.gcd (4 * u + v) (u + v) ∣ 3 * v := by
      have := Nat.dvd_sub (Dvd.dvd.mul_left (Nat.gcd_dvd_right (4 * u + v) (u + v)) 4)
        (Nat.gcd_dvd_left (4 * u + v) (u + v))
      rwa [show 4 * (u + v) - (4 * u + v) = 3 * v by omega] at this
    have g3 : Nat.gcd (4 * u + v) (u + v) ∣ 3 := by
      have := Nat.dvd_gcd g1 g2
      rwa [Nat.gcd_mul_left, hcuv.gcd_eq_one, mul_one] at this
    rcases (Nat.dvd_prime Nat.prime_three).mp g3 with h | h
    · exact h
    · exfalso
      have h3 : 3 ∣ (2 * A) ^ 2 + D ^ 2 := by
        rw [← hU₀, ← hD, ← h]; exact Nat.gcd_dvd_right _ _
      obtain ⟨h3a, h3d⟩ := three_dvd_of_sq_add_sq h3
      have h3A : 3 ∣ A := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h3a)
      have := Nat.dvd_gcd h3A h3d
      rw [hAD.gcd_eq_one] at this
      omega
  obtain ⟨T, hT⟩ := sq_of_coprime_mul hcop3 hxx.symm
  obtain ⟨S, hS⟩ := sq_of_coprime_mul hcop3.symm (by rw [mul_comm]; exact hxx.symm)
  exact ⟨A, D, hA, hDo, hAD, ⟨S, by rw [← hS, hU₀, hD]; ring⟩,
    ⟨T, by rw [← hT, hU₀, hD]; ring⟩⟩

/-- Four squares in arithmetic progression with difference `r > 0` (natural numbers). -/
theorem no_fourSquares_nat : ∀ r : ℕ, 0 < r → ∀ a b c d : ℕ,
    b ^ 2 = a ^ 2 + r → c ^ 2 = a ^ 2 + 2 * r → d ^ 2 = a ^ 2 + 3 * r → False := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr a b c d hb hc hd
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd a b := ⟨_, rfl⟩
  by_cases hg : g = 1
  · obtain ⟨A, D, h⟩ := badPair_of_fourSquares hr (hgdef ▸ hg) hb hc hd
    exact no_bad A D h
  · have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hb; omega
      · exact h0
    have hg0 : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_right a hb0
    have hg1 : 1 < g := by omega
    obtain ⟨a', ha'⟩ : g ∣ a := hgdef ▸ Nat.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ : g ∣ b := hgdef ▸ Nat.gcd_dvd_right a b
    have hg2 : 0 < g ^ 2 := by positivity
    have hgr : g ^ 2 ∣ r := by
      have h1 : g ^ 2 ∣ a ^ 2 + r := by rw [← hb, hb']; exact ⟨b' ^ 2, by ring⟩
      exact (Nat.dvd_add_right ⟨a' ^ 2, by rw [ha']; ring⟩).mp h1
    obtain ⟨r', hr'⟩ := hgr
    have hgc : g ∣ c := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, hc, ha', hr']
      exact ⟨a' ^ 2 + 2 * r', by ring⟩
    have hgd : g ∣ d := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, hd, ha', hr']
      exact ⟨a' ^ 2 + 3 * r', by ring⟩
    obtain ⟨c', hc'⟩ := hgc
    obtain ⟨d', hd'⟩ := hgd
    have hr'0 : 0 < r' := Nat.pos_of_ne_zero (by rintro rfl; simp at hr'; omega)
    have hlt : r' < r := by
      rw [hr']
      have : 4 ≤ g ^ 2 := by nlinarith
      nlinarith
    refine ih r' hlt hr'0 a' b' c' d' ?_ ?_ ?_
    · apply Nat.eq_of_mul_eq_mul_left hg2
      have := hb; rw [ha', hb', hr'] at this; linarith
    · apply Nat.eq_of_mul_eq_mul_left hg2
      have := hc; rw [ha', hc', hr'] at this; linarith
    · apply Nat.eq_of_mul_eq_mul_left hg2
      have := hd; rw [ha', hd', hr'] at this; linarith

/-- **Fermat's four squares theorem**: there are no four distinct squares in arithmetic
progression. -/
theorem fermatFourSquaresAP : FermatFourSquaresAP := by
  intro a b c d r hr hb hc hd
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · -- reverse the progression
    apply no_fourSquares_nat (-r).toNat (by omega) d.natAbs c.natAbs b.natAbs a.natAbs
    · have : (((c.natAbs ^ 2 : ℕ)) : ℤ) = ((d.natAbs ^ 2 + (-r).toNat : ℕ) : ℤ) := by
        push_cast; rw [sq_abs, sq_abs, Int.toNat_of_nonneg (by omega)]; linarith
      exact_mod_cast this
    · have : (((b.natAbs ^ 2 : ℕ)) : ℤ) = ((d.natAbs ^ 2 + 2 * (-r).toNat : ℕ) : ℤ) := by
        push_cast; rw [sq_abs, sq_abs, Int.toNat_of_nonneg (by omega)]; linarith
      exact_mod_cast this
    · have : (((a.natAbs ^ 2 : ℕ)) : ℤ) = ((d.natAbs ^ 2 + 3 * (-r).toNat : ℕ) : ℤ) := by
        push_cast; rw [sq_abs, sq_abs, Int.toNat_of_nonneg (by omega)]; linarith
      exact_mod_cast this
  · apply no_fourSquares_nat r.toNat (by omega) a.natAbs b.natAbs c.natAbs d.natAbs
    · have : (((b.natAbs ^ 2 : ℕ)) : ℤ) = ((a.natAbs ^ 2 + r.toNat : ℕ) : ℤ) := by
        push_cast; rw [sq_abs, sq_abs, Int.toNat_of_nonneg hpos.le]; linarith
      exact_mod_cast this
    · have : (((c.natAbs ^ 2 : ℕ)) : ℤ) = ((a.natAbs ^ 2 + 2 * r.toNat : ℕ) : ℤ) := by
        push_cast; rw [sq_abs, sq_abs, Int.toNat_of_nonneg hpos.le]; linarith
      exact_mod_cast this
    · have : (((d.natAbs ^ 2 : ℕ)) : ℤ) = ((a.natAbs ^ 2 + 3 * r.toNat : ℕ) : ℤ) := by
        push_cast; rw [sq_abs, sq_abs, Int.toNat_of_nonneg hpos.le]; linarith
      exact_mod_cast this

/-- The remark after `thm:main`, now unconditional: the condition `r ≠ s` can be dropped. -/
theorem main_without_ne' (E : ℕ) :
    (∃ m, IsMagicSquareOfSquares m ∧ m 1 1 = E ^ 2) ↔
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
        InT E s ∧ InT E r ∧ InT E (r + s) ∧ InT E (r + 2 * s) :=
  main_without_ne fermatFourSquaresAP E

end MagicSquares
