import MagicSquares.Triangles

/-!
# Necessary conditions: `lem:twelve` and `prop:local`

* `InT.twelve_dvd`: `lem:twelve`, every element of `T(E)` is divisible by `12`.
  The paper argues from the parametrization of Pythagorean triples; here we use
  the equivalent residue check `p² + q² = E²` modulo `8` and modulo `3`, decided
  over `ZMod 8` and `ZMod 3`.
* `IsPrimitive`: no prime divides all nine entries. `isPrimitive_iff_gcd` shows this is
  `gcd` of the entries `= 1`; since a prime divides `A²` iff it divides `A`
  (`isPrimitive_iff_roots`), it is the paper's `gcd(A, …, I) = 1` on the roots
  (`IsMagicSquareOfSquares.isPrimitive_iff_gcd_roots`).
* `prime_factor_mod_four`: `prop:local` (1).
* `entries_mod_24`, `roots_coprime_six`, `magicSum_mod_72`: `prop:local` (3).

`prop:local` (2), `τ(E) ≥ 9`, rests on `lem:count` (Jacobi's two-square count)
and is not formalized here.
-/

namespace MagicSquares

/-- Read off `a % n` from an equation `(a : ZMod n) = b`. -/
theorem mod_eq_val_of_cast {n a : ℕ} {b : ZMod n} (h : (a : ZMod n) = b) :
    a % n = b.val := by
  rw [← ZMod.val_natCast, h]

/-- `lem:twelve`: every element of `T(E)` is divisible by `12`. -/
theorem InT.twelve_dvd {E n : ℕ} (h : InT E n) : 12 ∣ n := by
  obtain ⟨p, q, -, -, hpq, rfl⟩ := h
  have k8 : ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 = z ^ 2 → x * y = 0 ∨ x * y = 4 := by decide
  have k3 : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 = z ^ 2 → x * y = 0 := by decide
  have h8 : (p : ZMod 8) ^ 2 + (q : ZMod 8) ^ 2 = (E : ZMod 8) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod 8) hpq
    push_cast at this
    exact this
  have h3 : (p : ZMod 3) ^ 2 + (q : ZMod 3) ^ 2 = (E : ZMod 3) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod 3) hpq
    push_cast at this
    exact this
  have a8 := k8 _ _ _ h8
  have a3 := k3 _ _ _ h3
  rw [← Nat.cast_mul] at a8 a3
  have m3 : p * q % 3 = 0 := mod_eq_val_of_cast a3
  rcases a8 with a8 | a8
  · have m8 : p * q % 8 = 0 := mod_eq_val_of_cast a8
    omega
  · have m8 : p * q % 8 = 4 := mod_eq_val_of_cast a8
    omega

/-- A magic square (of squares) is primitive if no prime divides all nine entries,
equivalently all nine roots. -/
def IsPrimitive (m : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ¬ ∀ i j, ℓ ∣ m i j

/-- `IsPrimitive` is the paper's condition: the nine entries have greatest common
divisor `1`. -/
theorem isPrimitive_iff_gcd (m : Fin 3 → Fin 3 → ℕ) :
    IsPrimitive m ↔ (Finset.univ : Finset (Fin 3 × Fin 3)).gcd (fun p => m p.1 p.2) = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  simp only [IsPrimitive, Finset.dvd_gcd_iff, Finset.mem_univ, true_implies, Prod.forall]

/-- A prime divides all nine squares iff it divides all nine roots, so primitivity can
be read off the roots. -/
theorem isPrimitive_iff_roots {m r : Fin 3 → Fin 3 → ℕ} (hr : ∀ i j, m i j = r i j ^ 2) :
    IsPrimitive m ↔ IsPrimitive r := by
  refine forall_congr' fun ℓ => imp_congr_right fun hℓ => not_congr <|
    forall₂_congr fun i j => ?_
  rw [hr]
  exact ⟨hℓ.dvd_of_dvd_pow, fun h => dvd_pow h two_ne_zero⟩

/-- For a magic square of squares, primitivity is the paper's `gcd(A, …, I) = 1` on the
roots `A, …, I`. -/
theorem IsMagicSquareOfSquares.isPrimitive_iff_gcd_roots {m : Fin 3 → Fin 3 → ℕ}
    (hm : IsMagicSquareOfSquares m) :
    ∃ r : Fin 3 → Fin 3 → ℕ, (∀ i j, m i j = r i j ^ 2) ∧
      (IsPrimitive m ↔ (Finset.univ : Finset (Fin 3 × Fin 3)).gcd (fun p => r p.1 p.2) = 1) := by
  choose r hr using fun i j => (hm.2.1 i j).2
  have hr' : ∀ i j, m i j = r i j ^ 2 := fun i j => by rw [sq]; exact hr i j
  exact ⟨r, hr', (isPrimitive_iff_roots hr').trans (isPrimitive_iff_gcd r)⟩

/-- If `A² + I² = 2E²` and `ℓ ∣ E` with `ℓ = 2` or `ℓ ≡ 3 (mod 4)` prime, then
`ℓ ∣ A` and `ℓ ∣ I`. -/
theorem dvd_of_sq_add_sq {ℓ A I E : ℕ} (hℓ : ℓ.Prime) (h : A ^ 2 + I ^ 2 = 2 * E ^ 2)
    (hE : ℓ ∣ E) (h23 : ℓ = 2 ∨ ℓ % 4 = 3) : ℓ ∣ A ∧ ℓ ∣ I := by
  rcases h23 with rfl | h3
  · -- two odd squares sum to 2 mod 4, an odd and an even square to an odd number
    obtain ⟨k, rfl⟩ := hE
    rcases Nat.even_or_odd' A with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' I with ⟨i, rfl | rfl⟩ <;> ring_nf at h <;> omega
  · have := Fact.mk hℓ
    have hsum : ((A : ZMod ℓ)) ^ 2 + (I : ZMod ℓ) ^ 2 = 0 := by
      have hc : ((A ^ 2 + I ^ 2 : ℕ) : ZMod ℓ) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, h]
        exact Dvd.dvd.mul_left (dvd_pow hE two_ne_zero) 2
      exact_mod_cast hc
    have hI : (I : ZMod ℓ) = 0 := by
      by_contra hI
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hI (eq_neg_of_add_eq_zero_left hsum) h3
    have hIdvd : ℓ ∣ I := (ZMod.natCast_eq_zero_iff I ℓ).mp hI
    refine ⟨hℓ.dvd_of_dvd_pow (n := 2) ?_, hIdvd⟩
    have : ℓ ∣ A ^ 2 + I ^ 2 := by rw [h]; exact Dvd.dvd.mul_left (dvd_pow hE two_ne_zero) 2
    exact (Nat.dvd_add_right (dvd_pow hIdvd two_ne_zero)).mp (by rwa [add_comm] at this)

section Square

variable {m : Fin 3 → Fin 3 → ℕ} {E : ℕ}

/-- For a pair `P + Q = 2E²` of squares and `ℓ ∣ E` as above, `ℓ` divides both. -/
theorem pair_dvd {ℓ P Q : ℕ} (hℓ : ℓ.Prime) (hsum : P + Q = 2 * E ^ 2)
    (hP : IsSquare P) (hQ : IsSquare Q) (hE : ℓ ∣ E) (h23 : ℓ = 2 ∨ ℓ % 4 = 3) :
    ℓ ∣ P ∧ ℓ ∣ Q := by
  obtain ⟨A, rfl⟩ := hP
  obtain ⟨I, rfl⟩ := hQ
  obtain ⟨hA, hI⟩ := dvd_of_sq_add_sq (A := A) (I := I) (E := E) hℓ
    (by simp only [sq] at hsum ⊢; exact hsum) hE h23
  exact ⟨Dvd.dvd.mul_left hA A, Dvd.dvd.mul_left hI I⟩

/-- `prop:local` (1): every prime factor of the centre root `E` of a primitive
magic square of squares is `≡ 1 (mod 4)`. -/
theorem prime_factor_mod_four (hm : IsMagicSquareOfSquares m) (hprim : IsPrimitive m)
    (hc : m 1 1 = E ^ 2) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ E) : ℓ % 4 = 1 := by
  obtain ⟨-, hsq, t, ht⟩ := hm
  have h23 : ℓ = 2 ∨ ℓ % 4 = 3 ∨ ℓ % 4 = 1 := by
    rcases hℓ.eq_two_or_odd with h2 | hodd
    · exact Or.inl h2
    · omega
  rcases h23 with h2 | h3 | h1
  rotate_left 2
  · exact h1
  all_goals
    exfalso
    have h23' : ℓ = 2 ∨ ℓ % 4 = 3 := by omega
    obtain ⟨e1, e2, e3, e4⟩ := ht.pairs
    rw [hc] at e1 e2 e3 e4
    obtain ⟨d00, d22⟩ := pair_dvd hℓ e1 (hsq 0 0).2 (hsq 2 2).2 hdvd h23'
    obtain ⟨d01, d21⟩ := pair_dvd hℓ e2 (hsq 0 1).2 (hsq 2 1).2 hdvd h23'
    obtain ⟨d02, d20⟩ := pair_dvd hℓ e3 (hsq 0 2).2 (hsq 2 0).2 hdvd h23'
    obtain ⟨d10, d12⟩ := pair_dvd hℓ e4 (hsq 1 0).2 (hsq 1 2).2 hdvd h23'
    have d11 : ℓ ∣ m 1 1 := hc ▸ dvd_pow hdvd two_ne_zero
    apply hprim ℓ hℓ
    intro i j
    fin_cases i <;> fin_cases j <;> assumption

/-- In particular `E` is odd and prime to `3`. -/
theorem centre_coprime_six (hm : IsMagicSquareOfSquares m) (hprim : IsPrimitive m)
    (hc : m 1 1 = E ^ 2) : ¬ 2 ∣ E ∧ ¬ 3 ∣ E :=
  ⟨fun h => by have := prime_factor_mod_four hm hprim hc Nat.prime_two h; omega,
   fun h => by have := prime_factor_mod_four hm hprim hc Nat.prime_three h; omega⟩

theorem sq_mod_24 {E : ℕ} (h2 : ¬ 2 ∣ E) (h3 : ¬ 3 ∣ E) : E ^ 2 % 24 = 1 := by
  have hlt := Nat.mod_lt E (show 24 > 0 by norm_num)
  rw [Nat.pow_mod]
  interval_cases hE : E % 24 <;> omega

/-- `prop:local` (3): every entry of a primitive magic square of squares is
`≡ 1 (mod 24)`. -/
theorem entries_mod_24 (hm : IsMagicSquareOfSquares m) (hprim : IsPrimitive m)
    (hc : m 1 1 = E ^ 2) : ∀ i j, m i j % 24 = 1 := by
  obtain ⟨h2, h3⟩ := centre_coprime_six hm hprim hc
  have hE := sq_mod_24 h2 h3
  obtain ⟨hinj, hsq, t, ht⟩ := hm
  have hne : ∀ {k₁ l₁ k₂ l₂ : Fin 3}, ¬ (k₁ = k₂ ∧ l₁ = l₂) → m k₁ l₁ ≠ m k₂ l₂ :=
    fun h e => h (hinj e)
  obtain ⟨e1, e2, e3, e4⟩ := ht.pairs
  obtain ⟨n1, hT1, s1⟩ := pair_step (E := E) (by omega) (hne (by decide)) (hsq 0 0) (hsq 2 2)
  obtain ⟨n2, hT2, s2⟩ := pair_step (E := E) (by omega) (hne (by decide)) (hsq 0 1) (hsq 2 1)
  obtain ⟨n3, hT3, s3⟩ := pair_step (E := E) (by omega) (hne (by decide)) (hsq 0 2) (hsq 2 0)
  obtain ⟨n4, hT4, s4⟩ := pair_step (E := E) (by omega) (hne (by decide)) (hsq 1 0) (hsq 1 2)
  have t1 := hT1.twelve_dvd
  have t2 := hT2.twelve_dvd
  have t3 := hT3.twelve_dvd
  have t4 := hT4.twelve_dvd
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- `prop:local` (3): all nine roots are odd and prime to `3`. -/
theorem roots_coprime_six (hm : IsMagicSquareOfSquares m) (hprim : IsPrimitive m)
    (hc : m 1 1 = E ^ 2) {i j : Fin 3} {X : ℕ} (hX : m i j = X ^ 2) :
    ¬ 2 ∣ X ∧ ¬ 3 ∣ X := by
  have h := entries_mod_24 hm hprim hc i j
  rw [hX] at h
  exact ⟨fun h2 => by have := dvd_pow h2 two_ne_zero; omega,
    fun h3 => by have := dvd_pow h3 two_ne_zero; omega⟩

/-- `prop:local` (3): the magic sum is `≡ 3 (mod 72)`. -/
theorem magicSum_mod_72 (hm : IsMagicSquareOfSquares m) (hprim : IsPrimitive m)
    (hc : m 1 1 = E ^ 2) {t : ℕ} (ht : IsMagic m t) : t % 72 = 3 := by
  obtain ⟨h2, h3⟩ := centre_coprime_six hm hprim hc
  have hE := sq_mod_24 h2 h3
  have := ht.sum_eq_three_mul_centre
  omega

end Square

end MagicSquares
