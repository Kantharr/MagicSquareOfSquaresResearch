import MagicSquares.CountPrim

/-!
# `lem:count`: `|T(E)| = (τ(E) - 1) / 2`, and `prop:local` (2)

Here `τ(E) = ∏ (2aᵢ + 1)` over the primes `pᵢ ≡ 1 (mod 4)` with `pᵢ^{aᵢ} ∥ E`
(`tau1`). The paper derives `lem:count` from Jacobi's two-square theorem; here:

1. `card_tSet`: distinct pairs `p > q > 0` give distinct products `pq`.
2. `card_pairsT`: grouping by `g = gcd(p, q)`, the pairs with `p² + q² = E²` are in
   bijection with the primitive representations of `(E/g)²`; summing over `d = E/g`,
   `#pairs = Σ_{d ∣ E} #primReps(d²)`.
3. `two_mul_card_primReps_sq`: `2 #primReps(d²) + [d = 1] = H(d)`, where
   `H(d) = 2^{ω(d)}` if every prime factor of `d` is `≡ 1 (mod 4)` and `0` otherwise
   (from `numRoots_eq_two_mul` and `numRoots_eq`, or no representation at all).
4. `sum_divisors_H`: `Σ_{d ∣ E} H(d) = τ(E)`, as both sides are multiplicative.
-/

namespace MagicSquares

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-! ## `τ(E)` and the function `H` -/

/-- `τ(E) = ∏ (2a + 1)` over the prime powers `p^a ∥ E` with `p ≡ 1 (mod 4)`. -/
def tau1 (E : ℕ) : ℕ := E.factorization.prod fun p k => if p % 4 = 1 then 2 * k + 1 else 1

/-- `H(d) = 2^{ω(d)}` if every prime factor of `d` is `≡ 1 (mod 4)`, else `0`. -/
def goodH (d : ℕ) : ℕ :=
  if ∀ p ∈ d.primeFactors, p % 4 = 1 then 2 ^ d.primeFactors.card else 0

/-- `H` as an arithmetic function. -/
def Hf : ArithmeticFunction ℕ := ⟨fun d => if d = 0 then 0 else goodH d, by simp⟩

theorem Hf_apply {d : ℕ} (hd : d ≠ 0) : Hf d = goodH d := by
  simp [Hf, hd]

theorem Hf_isMultiplicative : Hf.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [Hf_apply, goodH], fun {m n} hm hn hmn => ?_⟩
  rw [Hf_apply (mul_ne_zero hm hn), Hf_apply hm, Hf_apply hn]
  unfold goodH
  rw [Nat.Coprime.primeFactors_mul hmn,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hmn)]
  by_cases h1 : ∀ p ∈ m.primeFactors, p % 4 = 1
  · by_cases h2 : ∀ p ∈ n.primeFactors, p % 4 = 1
    · have h12 : ∀ p ∈ m.primeFactors ∪ n.primeFactors, p % 4 = 1 := by
        intro p hp
        rcases Finset.mem_union.mp hp with h | h
        exacts [h1 p h, h2 p h]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h12), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2), pow_add]
    · have h12 : ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, p % 4 = 1 :=
        fun h => h2 (fun p hp => h p (Finset.mem_union_right _ hp))
      rw [ite_eq_right_of_eq_false _ _ (eq_false h12), ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
  · have h12 : ¬ ∀ p ∈ m.primeFactors ∪ n.primeFactors, p % 4 = 1 :=
      fun h => h1 (fun p hp => h p (Finset.mem_union_left _ hp))
    rw [ite_eq_right_of_eq_false _ _ (eq_false h12), ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]

theorem sum_divisors_prime_pow_Hf {p k : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ k).divisors, Hf d = if p % 4 = 1 then 2 * k + 1 else 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
  have h0 : Hf (p ^ 0) = 1 := by rw [pow_zero, Hf_apply one_ne_zero]; simp [goodH]
  have hs : ∀ i ∈ Finset.range k, Hf (p ^ (i + 1)) = if p % 4 = 1 then 2 else 0 := by
    intro i _
    rw [Hf_apply (pow_ne_zero _ hp.ne_zero)]
    unfold goodH
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero i) hp]
    simp
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl hs, h0, Finset.sum_const, Finset.card_range, smul_eq_mul]
  split_ifs <;> ring

/-- `Σ_{d ∣ E} H(d) = τ(E)`. -/
theorem sum_divisors_H {E : ℕ} (hE : E ≠ 0) : ∑ d ∈ E.divisors, Hf d = tau1 E := by
  rw [← zeta_mul_apply]
  rw [IsMultiplicative.multiplicative_factorization _
    (isMultiplicative_zeta.mul Hf_isMultiplicative) hE]
  unfold tau1
  apply Finsupp.prod_congr
  intro p hp
  rw [zeta_mul_apply]
  exact sum_divisors_prime_pow_Hf (Nat.prime_of_mem_primeFactors hp)

/-! ## Primitive representations of `d²` -/

theorem primReps_one : primReps 1 = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_primReps, Finset.notMem_empty, iff_false]
  rintro ⟨hba, hb, -, h⟩
  have : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb
  have : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-- No primitive representation of `n` when `4 ∣ n` or a prime `≡ 3 (mod 4)` divides `n`. -/
theorem primReps_eq_empty {n : ℕ} (h : 4 ∣ n ∨ ∃ q ∈ n.primeFactors, q % 4 = 3) :
    primReps n = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_primReps, Finset.notMem_empty, iff_false]
  rintro ⟨-, -, hco, hsum⟩
  have hsq : IsSquare (-1 : ZMod n) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime hsum.symm hco
  rcases h with h4 | ⟨q, hq, hq3⟩
  · have h4' := ZMod.isSquare_neg_one_of_dvd h4 hsq
    revert h4'
    unfold IsSquare
    decide
  · exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq hsq hq3

/-- `2 #primReps(d²) + [d = 1] = H(d)` for `d ≠ 0`. -/
theorem two_mul_card_primReps_sq {d : ℕ} (hd : d ≠ 0) :
    2 * (primReps (d ^ 2)).card + (if d = 1 then 1 else 0) = Hf d := by
  rw [Hf_apply hd]
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · obtain rfl : d = 1 := by omega
    simp [primReps_one, goodH]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
  unfold goodH
  split_ifs with hgood
  · -- `d` is odd and `d² > 2`
    have hodd : ¬ 2 ∣ d := by
      intro h2d
      have := hgood 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd⟩)
      omega
    have hodd2 : ¬ 2 ∣ d ^ 2 := fun h => hodd (Nat.prime_two.dvd_of_dvd_pow h)
    have hd3 : 2 < d ^ 2 := by nlinarith
    have hgood2 : ∀ p ∈ (d ^ 2).primeFactors, p % 4 = 1 := by
      rwa [Nat.primeFactors_pow _ two_ne_zero]
    have := numRoots_eq (pow_ne_zero 2 hd) hgood2
    rw [numRoots_eq_two_mul hd3 hodd2, Nat.primeFactors_pow _ two_ne_zero] at this
    exact this
  · -- some prime factor is `2` or `≡ 3 (mod 4)`
    push Not at hgood
    obtain ⟨q, hq, hq1⟩ := hgood
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rw [primReps_eq_empty, Finset.card_empty, mul_zero]
    rcases hqp.eq_two_or_odd with rfl | hodd
    · left
      exact (pow_dvd_pow_of_dvd hqd 2 : 2 ^ 2 ∣ d ^ 2)
    · right
      refine ⟨q, ?_, by omega⟩
      rw [Nat.primeFactors_pow _ two_ne_zero]
      exact hq

/-! ## The pairs `(p, q)` and the set `T(E)` -/

/-- The pairs `p > q > 0` with `p² + q² = E²`. -/
def pairsT (E : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (E + 1)) ×ˢ (Finset.range (E + 1))).filter
    (fun x => x.2 < x.1 ∧ 0 < x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = E ^ 2)

theorem mem_pairsT {E p q : ℕ} :
    (p, q) ∈ pairsT E ↔ q < p ∧ 0 < q ∧ p ^ 2 + q ^ 2 = E ^ 2 := by
  simp only [pairsT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, h1, h2, h3⟩
    · by_contra h; have := not_lt.mp h; nlinarith
    · by_contra h; have := not_lt.mp h; nlinarith

/-- `T(E)` as a finite set. -/
def tSet (E : ℕ) : Finset ℕ := (pairsT E).image (fun x => x.1 * x.2)

theorem mem_tSet {E n : ℕ} : n ∈ tSet E ↔ InT E n := by
  simp only [tSet, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨p, q, h, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_pairsT.mp h
    exact ⟨p, q, h1, h2, h3, rfl⟩
  · rintro ⟨p, q, h1, h2, h3, rfl⟩
    exact ⟨p, q, mem_pairsT.mpr ⟨h1, h2, h3⟩, rfl⟩

/-- Distinct pairs have distinct products: `(p ± q)² = E² ± 2pq` determine `p, q`. -/
theorem card_tSet (E : ℕ) : (tSet E).card = (pairsT E).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨p, q⟩ hx ⟨p', q'⟩ hy hpq
  obtain ⟨h1, h2, h3⟩ := mem_pairsT.mp (Finset.mem_coe.mp hx)
  obtain ⟨h1', h2', h3'⟩ := mem_pairsT.mp (Finset.mem_coe.mp hy)
  simp only at hpq
  have hz : (p : ℤ) * q = p' * q' := by exact_mod_cast hpq
  have H3 : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (E : ℤ) ^ 2 := by exact_mod_cast h3
  have H3' : (p' : ℤ) ^ 2 + (q' : ℤ) ^ 2 = (E : ℤ) ^ 2 := by exact_mod_cast h3'
  have hs : (p : ℤ) + q = p' + q' := by
    have h : ((p : ℤ) + q) ^ 2 = ((p' : ℤ) + q') ^ 2 := by
      linear_combination H3 - H3' + 2 * hz
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h
  have hd : (p : ℤ) - q = p' - q' := by
    have h : ((p : ℤ) - q) ^ 2 = ((p' : ℤ) - q') ^ 2 := by
      linear_combination ((p : ℤ) + q + p' + q') * hs - 4 * hz
    exact (pow_left_inj₀ (by omega) (by omega) two_ne_zero).mp h
  simp only [Prod.mk.injEq]
  omega

/-- Grouping by `gcd(p, q)`: `#pairs(E) = Σ_{d ∣ E} #primReps(d²)`. -/
theorem card_pairsT {E : ℕ} (hE : E ≠ 0) :
    (pairsT E).card = ∑ d ∈ E.divisors, (primReps (d ^ 2)).card := by
  rw [← Nat.sum_div_divisors E (fun d => (primReps (d ^ 2)).card)]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Nat.gcd x.1 x.2) (t := E.divisors)]
  · apply Finset.sum_congr rfl
    intro g hg
    have hgE : g ∣ E := Nat.dvd_of_mem_divisors hg
    have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
    obtain ⟨E', hE'⟩ := hgE
    have hdiv : E / g = E' := by rw [hE', Nat.mul_div_cancel_left _ hg0]
    rw [hdiv]
    apply Finset.card_nbij' (fun x => (x.1 / g, x.2 / g)) (fun y => (g * y.1, g * y.2))
    · rintro ⟨p, q⟩ hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨hx, hgcd⟩ := hx
      obtain ⟨h1, h2, h3⟩ := mem_pairsT.mp hx
      simp only [Finset.mem_coe]
      have hp : p = g * (p / g) := (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left p q)).symm
      have hq : q = g * (q / g) := (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right p q)).symm
      refine mem_primReps.mpr ⟨?_, ?_, ?_, ?_⟩
      · exact Nat.lt_of_mul_lt_mul_left (by rw [← hp, ← hq]; exact h1)
      · exact Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hq; omega)
      · rw [← hgcd]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right p h2)
      · have e1 : g ^ 2 * ((p / g) ^ 2 + (q / g) ^ 2) = g ^ 2 * E' ^ 2 := by
          calc g ^ 2 * ((p / g) ^ 2 + (q / g) ^ 2)
              = (g * (p / g)) ^ 2 + (g * (q / g)) ^ 2 := by ring
            _ = E ^ 2 := by rw [← hp, ← hq, h3]
            _ = g ^ 2 * E' ^ 2 := by rw [hE']; ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) e1
    · rintro ⟨a, b⟩ hy
      simp only [Finset.mem_coe] at hy
      obtain ⟨h1, h2, h3, h4⟩ := mem_primReps.mp hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨mem_pairsT.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact Nat.mul_lt_mul_of_pos_left h1 hg0
      · exact Nat.mul_pos hg0 h2
      · rw [hE']
        calc (g * a) ^ 2 + (g * b) ^ 2 = g ^ 2 * (a ^ 2 + b ^ 2) := by ring
          _ = (g * E') ^ 2 := by rw [h4]; ring
      · rw [Nat.gcd_mul_left, h3.gcd_eq_one, mul_one]
    · rintro ⟨p, q⟩ hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
      obtain ⟨-, hgcd⟩ := hx
      simp only [Prod.mk.injEq]
      exact ⟨Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left p q),
        Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right p q)⟩
    · rintro ⟨a, b⟩ -
      simp only [Prod.mk.injEq]
      exact ⟨Nat.mul_div_cancel_left a hg0, Nat.mul_div_cancel_left b hg0⟩
  · -- `gcd(p, q)` divides `E`
    rintro ⟨p, q⟩ hx
    obtain ⟨h1, h2, h3⟩ := mem_pairsT.mp (Finset.mem_coe.mp hx)
    simp only [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hE⟩
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← h3]
    exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left p q) 2)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right p q) 2)

/-! ## `lem:count` -/

/-- `lem:count`: `2 |T(E)| + 1 = τ(E)` for `E ≥ 1`, i.e. `|T(E)| = (τ(E) - 1)/2`. -/
theorem lem_count {E : ℕ} (hE : E ≠ 0) : 2 * (tSet E).card + 1 = tau1 E := by
  rw [card_tSet, card_pairsT hE, ← sum_divisors_H hE, Finset.mul_sum]
  have h1 : ∑ d ∈ E.divisors, (if d = 1 then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq' E.divisors 1 (fun _ => 1)]
    simp [Nat.one_mem_divisors.mpr hE]
  rw [← h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  exact two_mul_card_primReps_sq (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))

/-- `prop:local` (2): the centre `E²` of a magic square of squares has `τ(E) ≥ 9`. -/
theorem tau1_ge_nine {m : Fin 3 → Fin 3 → ℕ} {E : ℕ} (hm : IsMagicSquareOfSquares m)
    (hc : m 1 1 = E ^ 2) : 9 ≤ tau1 E := by
  have hE : E ≠ 0 := by
    rintro rfl
    have := (hm.2.1 1 1).1
    simp [hc] at this
  obtain ⟨r, s, hr, hs, hrs, h1, h2, h3, h4⟩ := (main E).1 ⟨m, hm, hc⟩
  have hsub : ({s, r, r + s, r + 2 * s} : Finset ℕ) ⊆ tSet E := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact mem_tSet.mpr ‹_›
  have hcard : ({s, r, r + s, r + 2 * s} : Finset ℕ).card = 4 :=
    Finset.card_eq_four.mpr ⟨s, r, r + s, r + 2 * s, Ne.symm hrs, by omega, by omega,
      by omega, by omega, by omega, rfl⟩
  have := Finset.card_le_card hsub
  have := lem_count hE
  omega

end MagicSquares
