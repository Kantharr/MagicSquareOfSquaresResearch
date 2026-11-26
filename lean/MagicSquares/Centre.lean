import MagicSquares.Statement

/-!
# Lemma `lem:centre`

In every `3 × 3` magic square with magic sum `S` we have `S = 3e`, and
`a + i = b + h = c + g = d + f = 2e`, where `e` is the centre.

Proved over `ℤ` (the setting of the Lucas parametrization) and over `ℕ` (the
setting of the problem statement).
-/

namespace MagicSquares

section Int

variable {m : Fin 3 → Fin 3 → ℤ} {t : ℤ}

/-- `lem:centre`, first part, over `ℤ`: the magic sum is three times the centre. -/
theorem IsMagic.sum_eq_three_mul_centre_int (h : IsMagic m t) : t = 3 * m 1 1 := by
  obtain ⟨r0, r1, r2, -, c1, -, d, a⟩ := h.lines
  linarith

/-- `lem:centre`, second part, over `ℤ`: the four pairs through the centre each sum to `2e`. -/
theorem IsMagic.pairs_int (h : IsMagic m t) :
    m 0 0 + m 2 2 = 2 * m 1 1 ∧ m 0 1 + m 2 1 = 2 * m 1 1 ∧
    m 0 2 + m 2 0 = 2 * m 1 1 ∧ m 1 0 + m 1 2 = 2 * m 1 1 := by
  have ht := h.sum_eq_three_mul_centre_int
  obtain ⟨-, r1, -, -, c1, -, d, a⟩ := h.lines
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Int

section Nat

variable {m : Fin 3 → Fin 3 → ℕ} {t : ℕ}

/-- `lem:centre`, first part, over `ℕ`. -/
theorem IsMagic.sum_eq_three_mul_centre (h : IsMagic m t) : t = 3 * m 1 1 := by
  obtain ⟨r0, r1, r2, -, c1, -, d, a⟩ := h.lines
  omega

/-- `lem:centre`, second part, over `ℕ`. -/
theorem IsMagic.pairs (h : IsMagic m t) :
    m 0 0 + m 2 2 = 2 * m 1 1 ∧ m 0 1 + m 2 1 = 2 * m 1 1 ∧
    m 0 2 + m 2 0 = 2 * m 1 1 ∧ m 1 0 + m 1 2 = 2 * m 1 1 := by
  have ht := h.sum_eq_three_mul_centre
  obtain ⟨-, r1, -, -, c1, -, d, a⟩ := h.lines
  omega

end Nat

end MagicSquares
