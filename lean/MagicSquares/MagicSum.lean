import MagicSquares.Centre

/-!
# Proposition `prop:sum`

The magic sum of a `3 × 3` magic square of squares is `S = 3E²`, where `E²` is
the centre. In particular `S` is never a perfect square.

The paper argues via the irrationality of `√3`; here we use the equivalent
`3`-adic valuation argument: `v₃(3E²) = 1 + 2 v₃(E)` is odd while `v₃(J²)` is even.
-/

namespace MagicSquares

/-- `3 E² = J²` has no solution with `E ≠ 0`. -/
theorem three_mul_sq_ne_sq {E J : ℕ} (hE : E ≠ 0) : 3 * E ^ 2 ≠ J ^ 2 := by
  intro h
  have hv := congrArg (fun n => n.factorization 3) h
  simp only [Nat.factorization_mul (by norm_num : (3 : ℕ) ≠ 0) (pow_ne_zero 2 hE),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_three.factorization_self] at hv
  omega

/-- `prop:sum`: in a magic square of squares the magic sum is three times the
centre `E²`, and it is not a perfect square. -/
theorem magicSum_not_square {m : Fin 3 → Fin 3 → ℕ} (hm : IsMagicSquareOfSquares m)
    {t : ℕ} (ht : IsMagic m t) :
    (∃ E, m 1 1 = E ^ 2 ∧ t = 3 * E ^ 2) ∧ ¬ IsSquare t := by
  obtain ⟨-, hsq, -⟩ := hm
  obtain ⟨hpos, E, hE⟩ := hsq 1 1
  have hsum := ht.sum_eq_three_mul_centre
  have hE0 : E ≠ 0 := by
    rintro rfl
    simp at hE
    omega
  have ht3 : t = 3 * E ^ 2 := by rw [hsum, hE]; ring
  refine ⟨⟨E, by rw [hE]; ring, ht3⟩, ?_⟩
  rintro ⟨J, hJ⟩
  exact three_mul_sq_ne_sq hE0 (by rw [← ht3, hJ]; ring)

end MagicSquares
