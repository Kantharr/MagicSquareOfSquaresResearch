import MagicSquares.Count

/-!
# The exact size of `T(ℓᵏ)`: the remark after `thm:primepower`

For a prime `ℓ` and `k ≥ 0`:
* `tau1_prime_pow`: `τ(ℓᵏ) = 2k + 1` if `ℓ ≡ 1 (mod 4)`, else `1`.
* `card_tSet_prime_pow`: `|T(ℓᵏ)| = k` if `ℓ ≡ 1 (mod 4)`, else `0` (`lem:count`).
  In particular `T(ℓᵏ)` is empty for `ℓ = 2` and `ℓ ≡ 3 (mod 4)`
  (`not_InT_prime_pow`).
* `valuations_tSet_prime_pow`: for `ℓ ≡ 1 (mod 4)` the `ℓ`-adic valuations of the
  elements of `T(ℓᵏ)` are exactly `0, 2, …, 2k - 2`, each taken once
  (`injOn_factorization_tSet_prime_pow`); `exists_InT_factorization` restates this
  pointwise.

The valuations come from `InT.decomp` (each element is `ℓ^{2j} p₁ q₁` with `j < k` and
`ℓ ∤ p₁ q₁`) and `InT.eq_of_exactPow` (distinct elements have distinct valuations), so
`k` distinct values in `{0, 2, …, 2k - 2}` fill it.
-/

namespace MagicSquares

open Finset

/-- `τ` of a prime power. -/
theorem tau1_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    tau1 (ℓ ^ k) = if ℓ % 4 = 1 then 2 * k + 1 else 1 := by
  unfold tau1
  rw [hℓ.factorization_pow, Finsupp.prod_single_index (by split_ifs <;> rfl)]

/-- `|T(ℓᵏ)|`: `k` for `ℓ ≡ 1 (mod 4)`, otherwise `0`. -/
theorem card_tSet_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    (tSet (ℓ ^ k)).card = if ℓ % 4 = 1 then k else 0 := by
  have h := lem_count (pow_ne_zero k hℓ.ne_zero)
  rw [tau1_prime_pow hℓ] at h
  split_ifs at h ⊢ <;> omega

/-- `T(ℓᵏ)` is empty unless `ℓ ≡ 1 (mod 4)`. -/
theorem not_InT_prime_pow {ℓ k n : ℕ} (hℓ : ℓ.Prime) (h : ℓ % 4 ≠ 1) :
    ¬ InT (ℓ ^ k) n := by
  intro hn
  have hcard := card_tSet_prime_pow hℓ k
  rw [if_neg h, Finset.card_eq_zero] at hcard
  have := mem_tSet.mpr hn
  rw [hcard] at this
  simp at this

/-- An exact power read through `Nat.factorization`. -/
theorem ExactPow.factorization_eq {ℓ e n : ℕ} (hℓ : ℓ.Prime) (hn : n ≠ 0)
    (h : ExactPow ℓ e n) : n.factorization ℓ = e := by
  have h1 := (hℓ.pow_dvd_iff_le_factorization hn).mp h.1
  have h2 := mt (hℓ.pow_dvd_iff_le_factorization hn).mpr h.2
  omega

/-- Each element of `T(ℓᵏ)` has valuation `2j` for some `j < k`. -/
theorem InT.factorization_prime_pow {ℓ k n : ℕ} (hℓ : ℓ.Prime) (h : InT (ℓ ^ k) n) :
    ∃ j < k, n.factorization ℓ = 2 * j := by
  obtain ⟨j, p₁, q₁, hjk, hn, -, -, -, -, hnd⟩ := h.decomp hℓ
  refine ⟨j, hjk, ?_⟩
  have hE := exactPow_mul (e := 2 * j) hℓ.pos hnd
  rw [← hn] at hE
  exact hE.factorization_eq hℓ h.pos.ne'

/-- For `ℓ ≡ 1 (mod 4)`, distinct elements of `T(ℓᵏ)` have distinct valuations. -/
theorem injOn_factorization_tSet_prime_pow {ℓ k : ℕ} (hℓ : ℓ.Prime) (h1 : ℓ % 4 = 1) :
    Set.InjOn (fun n => n.factorization ℓ) (tSet (ℓ ^ k) : Set ℕ) := by
  intro n hn n' hn' heq
  have hT := mem_tSet.mp hn
  have hT' := mem_tSet.mp hn'
  have hodd : ℓ ≠ 2 := by omega
  obtain ⟨j, -, hj⟩ := hT.factorization_prime_pow hℓ
  obtain ⟨j', -, hj'⟩ := hT'.factorization_prime_pow hℓ
  have hx : ∀ {m : ℕ}, InT (ℓ ^ k) m → ExactPow ℓ (m.factorization ℓ) m := fun {m} hm =>
    ⟨(hℓ.pow_dvd_iff_le_factorization hm.pos.ne').mpr le_rfl,
     fun hd => by
       have := (hℓ.pow_dvd_iff_le_factorization hm.pos.ne').mp hd
       omega⟩
  have e := hx hT
  have e' := hx hT'
  simp only at heq
  rw [heq] at e
  exact hT.eq_of_exactPow hℓ hodd hT' e e'

/-- The remark after `thm:primepower`: for `ℓ ≡ 1 (mod 4)` the valuations of the `k`
elements of `T(ℓᵏ)` are exactly `0, 2, …, 2k - 2`. -/
theorem valuations_tSet_prime_pow {ℓ k : ℕ} (hℓ : ℓ.Prime) (h1 : ℓ % 4 = 1) :
    (tSet (ℓ ^ k)).image (fun n => n.factorization ℓ) = (range k).image (2 * ·) := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, hjk, hj⟩ := (mem_tSet.mp hn).factorization_prime_pow hℓ
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjk, hj.symm⟩
  · rw [Finset.card_image_of_injOn (injOn_factorization_tSet_prime_pow hℓ h1),
      card_tSet_prime_pow hℓ, if_pos h1,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h), card_range]

/-- Pointwise form: for `ℓ ≡ 1 (mod 4)` and each `j < k` there is an element of
`T(ℓᵏ)` with valuation exactly `2j` (unique by `injOn_factorization_tSet_prime_pow`). -/
theorem exists_InT_factorization {ℓ k j : ℕ} (hℓ : ℓ.Prime) (h1 : ℓ % 4 = 1) (hj : j < k) :
    ∃ n, InT (ℓ ^ k) n ∧ n.factorization ℓ = 2 * j := by
  have : 2 * j ∈ (tSet (ℓ ^ k)).image (fun n => n.factorization ℓ) := by
    rw [valuations_tSet_prime_pow hℓ h1]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  obtain ⟨n, hn, hv⟩ := Finset.mem_image.mp this
  exact ⟨n, mem_tSet.mp hn, hv⟩

end MagicSquares
