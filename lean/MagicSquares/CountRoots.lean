import MagicSquares.PrimePower

/-!
# Square roots of `-1` modulo `n`

`numRoots n` is the number of `t : ZMod n` with `t² = -1`.

* `numRoots_mul`: multiplicative over coprime factors (Chinese remainder theorem).
* `exists_sqrt_neg_one_prime_pow`: Hensel lifting from `p` to `pᵃ` for `p ≡ 1 (mod 4)`.
* `numRoots_prime_pow`: exactly two roots modulo `pᵃ`, `a ≥ 1`.
* `numRoots_eq`: `numRoots n = 2 ^ ω(n)` when every prime factor of `n` is `≡ 1 (mod 4)`.
-/

namespace MagicSquares

/-- The number of square roots of `-1` modulo `n`. -/
noncomputable def numRoots (n : ℕ) : ℕ := Nat.card {t : ZMod n // t ^ 2 = -1}

theorem numRoots_mul {m n : ℕ} (h : m.Coprime n) :
    numRoots (m * n) = numRoots m * numRoots n := by
  unfold numRoots
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine ((ZMod.chineseRemainder h).toEquiv.subtypeEquiv
    (q := fun x : ZMod m × ZMod n => x.1 ^ 2 = -1 ∧ x.2 ^ 2 = -1) ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun x : ZMod m => x ^ 2 = -1)
      (q := fun y : ZMod n => y ^ 2 = -1))
  intro t
  have hinj := (ZMod.chineseRemainder h).injective
  rw [← hinj.eq_iff, map_pow, map_neg, map_one, Prod.ext_iff]
  simp

theorem numRoots_one : numRoots 1 = 1 := by
  unfold numRoots
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨0, Subsingleton.elim _ _⟩, fun x => Subsingleton.elim _ _⟩

/-- Hensel lifting: for `p ≡ 1 (mod 4)` prime, `-1` is a square modulo every `pᵃ⁺¹`. -/
theorem exists_sqrt_neg_one_prime_pow {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∀ a : ℕ, ∃ t : ℤ, (p : ℤ) ^ (a + 1) ∣ t ^ 2 + 1 := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro a
  induction a with
  | zero =>
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    refine ⟨(y.val : ℤ), ?_⟩
    rw [zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hy, neg_add_cancel]
  | succ a ih =>
    obtain ⟨t, k, hk⟩ := ih
    -- `p ∤ 2t`
    have hnd : ¬ (p : ℤ) ∣ 2 * t := by
      intro h
      rcases hpI.dvd_or_dvd h with h2 | ht
      · have : p ∣ 2 := by exact_mod_cast h2
        have := Nat.le_of_dvd (by norm_num) this
        have := hp.two_le
        omega
      · have h1 : (p : ℤ) ∣ t ^ 2 + 1 := (dvd_pow_self _ (Nat.succ_ne_zero a)).trans ⟨k, hk⟩
        have : (p : ℤ) ∣ 1 := (Int.dvd_add_right (dvd_pow ht two_ne_zero)).mp h1
        exact hpI.not_isUnit (isUnit_of_dvd_one this)
    obtain ⟨u, v, huv⟩ := ((hpI.irreducible.coprime_iff_not_dvd.2 hnd).symm)
    refine ⟨t + (-k * u) * (p : ℤ) ^ (a + 1), k * v + (k * u) ^ 2 * (p : ℤ) ^ a, ?_⟩
    linear_combination hk - k * (p : ℤ) ^ (a + 1) * huv

/-- For `p ≡ 1 (mod 4)` prime and `a ≥ 1` there are exactly two square roots of `-1`
modulo `pᵃ`. -/
theorem numRoots_prime_pow {p a : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (ha : 0 < a) :
    numRoots (p ^ a) = 2 := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  obtain ⟨t0, ht0⟩ := exists_sqrt_neg_one_prime_pow hp hp1 (a - 1)
  rw [show a - 1 + 1 = a by omega] at ht0
  set t : ZMod (p ^ a) := (t0 : ZMod (p ^ a)) with ht
  have hcast : ∀ z : ℤ, (z : ZMod (p ^ a)) = 0 ↔ (p : ℤ) ^ a ∣ z := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  have htsq : t ^ 2 = -1 := by
    have := (hcast (t0 ^ 2 + 1)).mpr ht0
    push_cast at this
    rw [ht]; linear_combination this
  -- `p` does not divide `t0`
  have hpt : ¬ (p : ℤ) ∣ t0 := by
    intro h
    have h1 : (p : ℤ) ∣ t0 ^ 2 + 1 := (dvd_pow_self _ (by omega)).trans ht0
    have : (p : ℤ) ∣ 1 := (Int.dvd_add_right (dvd_pow h two_ne_zero)).mp h1
    exact hpI.not_isUnit (isUnit_of_dvd_one this)
  -- every root is `t` or `-t`
  have hroots : ∀ s : ZMod (p ^ a), s ^ 2 = -1 ↔ s = t ∨ s = -t := by
    intro s
    constructor
    · intro hs
      set S : ℤ := (s.val : ℤ)
      have hS : (S : ZMod (p ^ a)) = s := by simp [S]
      have hprod : (p : ℤ) ^ a ∣ (S - t0) * (S + t0) := by
        rw [← hcast]
        push_cast
        rw [hS, ← ht]
        linear_combination hs - htsq
      have hboth : ¬ ((p : ℤ) ∣ S - t0 ∧ (p : ℤ) ∣ S + t0) := by
        rintro ⟨h1, h2⟩
        have h3 : (p : ℤ) ∣ 2 * t0 := by
          have := dvd_sub h2 h1
          rwa [show S + t0 - (S - t0) = 2 * t0 by ring] at this
        rcases hpI.dvd_or_dvd h3 with h | h
        · have : p ∣ 2 := by exact_mod_cast h
          have := Nat.le_of_dvd (by norm_num) this
          have := hp.two_le
          omega
        · exact hpt h
      rcases int_prime_pow_dvd_of_dvd_mul hp hprod hboth with h | h
      · left
        have := (hcast _).mpr h
        push_cast at this
        rw [hS, ← ht] at this
        linear_combination this
      · right
        have := (hcast _).mpr h
        push_cast at this
        rw [hS, ← ht] at this
        linear_combination this
    · rintro (rfl | rfl)
      · exact htsq
      · rw [neg_sq]; exact htsq
  -- `t ≠ -t`
  have hne : t ≠ -t := by
    intro h
    have h2 : (2 * t0 : ZMod (p ^ a)) = 0 := by
      rw [← ht]; linear_combination h
    rw [show (2 * t0 : ZMod (p ^ a)) = ((2 * t0 : ℤ) : ZMod (p ^ a)) by push_cast; rfl,
      hcast] at h2
    have : (p : ℤ) ∣ 2 * t0 := (dvd_pow_self _ (by omega)).trans h2
    rcases hpI.dvd_or_dvd this with h | h
    · have : p ∣ 2 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) this
      have := hp.two_le
      omega
    · exact hpt h
  unfold numRoots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun s : ZMod (p ^ a) => s ^ 2 = -1) = {t, -t} := by
    ext s
    simp [hroots]
  rw [this, Finset.card_pair hne]

/-- If every prime factor of `n ≠ 0` is `≡ 1 (mod 4)`, then `-1` has exactly
`2 ^ ω(n)` square roots modulo `n`. -/
theorem numRoots_eq {n : ℕ} (hn : n ≠ 0) (hgood : ∀ p ∈ n.primeFactors, p % 4 = 1) :
    numRoots n = 2 ^ n.primeFactors.card := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact absurd rfl hn
  | prime_pow p k hp =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [numRoots_one]
    · rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton, pow_one]
      exact numRoots_prime_pow hp
        (hgood p (by rw [Nat.primeFactors_prime_pow hk.ne' hp]; simp)) hk
  | coprime a b ha hb hab iha ihb =>
    rw [numRoots_mul hab, Nat.Coprime.primeFactors_mul hab,
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hab), pow_add]
    rw [Nat.Coprime.primeFactors_mul hab] at hgood
    congr 1
    · exact iha (by omega) (fun p hp => hgood p (Finset.mem_union_left _ hp))
    · exact ihb (by omega) (fun p hp => hgood p (Finset.mem_union_right _ hp))

end MagicSquares
