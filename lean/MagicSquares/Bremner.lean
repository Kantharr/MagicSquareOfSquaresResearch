import MagicSquares.ThreePair

/-!
# Bremner's square: the check in Example `ex:near`

Bremner's 1999 square
```
373²     289²   565²
360721   425²   23²
205²     527²   222121
```
is a magic square with magic sum `541875 = 3 · 425²` whose entries are distinct and
positive, exactly seven of them squares (`bremner_card_squares`): all but `360721` and
`222121` (`bremner_isSquare_iff`). It has two complete pairs through the centre,
`289², 527²` and `565², 205²` (`bremner_sqPair`), and the other two pairs each contain a
non-square, so it is not of the three-pair shape (`bremner_not_threePairShape`).
Every check is a computation on numerals (`decide`, `norm_num`), evaluated by the kernel.
-/

namespace MagicSquares

open Finset

/-- Bremner's square, cells indexed as in `Statement.lean`. -/
def bremner : Fin 3 → Fin 3 → ℕ :=
  ![![373 ^ 2, 289 ^ 2, 565 ^ 2],
    ![360721, 425 ^ 2, 23 ^ 2],
    ![205 ^ 2, 527 ^ 2, 222121]]

/-- The magic sum is `541875 = 3 · 425²`, three times the centre. -/
theorem bremner_isMagic : IsMagic bremner 541875 := by
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
  · fin_cases i <;> simp [bremner, Fin.sum_univ_three]
  · fin_cases j <;> simp [bremner, Fin.sum_univ_three]
  · simp [bremner]
  · simp [bremner]

theorem bremner_magicSum : (541875 : ℕ) = 3 * 425 ^ 2 := by norm_num

theorem bremner_centre : bremner 1 1 = 425 ^ 2 := rfl

/-- The nine entries are distinct. -/
theorem bremner_injective : bremner.Injective2 := by
  intro a₁ a₂ b₁ b₂ h
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp_all [bremner]

theorem bremner_pos (i j : Fin 3) : 0 < bremner i j := by
  fin_cases i <;> fin_cases j <;> simp [bremner]

/-- Every entry except `360721` (row 1, column 0) and `222121` (row 2, column 2) is a
square. -/
theorem bremner_isSquare_iff (i j : Fin 3) :
    IsSquare (bremner i j) ↔ ¬ ((i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2)) := by
  fin_cases i <;> fin_cases j <;> norm_num [bremner]

/-- Exactly seven of the nine entries are squares. -/
theorem bremner_card_squares :
    (univ.filter fun p : Fin 3 × Fin 3 => IsSquare (bremner p.1 p.2)).card = 7 := by
  rw [Finset.filter_congr (q := fun p : Fin 3 × Fin 3 =>
    ¬ ((p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ p.2 = 2)))
    (fun p _ => bremner_isSquare_iff p.1 p.2)]
  decide

/-- Bremner's square as an integer grid, for comparison with `IsThreePairShape`. -/
def bremnerInt : Fin 3 → Fin 3 → ℤ := fun i j => (bremner i j : ℤ)

/-- The two complete pairs: `289², 527²` (column 1) and `565², 205²` (anti-diagonal). -/
theorem bremner_sqPair :
    SqPair (centrePair bremnerInt 1).1 (centrePair bremnerInt 1).2 ∧
      SqPair (centrePair bremnerInt 2).1 (centrePair bremnerInt 2).2 := by
  refine ⟨⟨?_, ⟨289, ?_⟩, ?_, ⟨527, ?_⟩⟩, ⟨?_, ⟨565, ?_⟩, ?_, ⟨205, ?_⟩⟩⟩ <;>
    simp [centrePair, bremnerInt, bremner]

/-- Bremner's square does not have the three-pair shape of Example `ex:near`: the
pairs `(373², 222121)` and `(360721, 23²)` each contain a non-square. -/
theorem bremner_not_threePairShape : ¬ IsThreePairShape bremnerInt 425 := by
  rintro ⟨-, -, -, j₀, h⟩
  -- `simp` moves `IsSquare` of a cast numeral back to `ℕ`, where `norm_num` decides it
  by_cases h0 : j₀ = 0
  · have := (h 3 (by rw [h0]; decide)).2.1
    simp [centrePair, bremnerInt, bremner] at this
    exact absurd this (by norm_num)
  · have := (h 0 (Ne.symm h0)).2.2.2
    simp [centrePair, bremnerInt, bremner] at this
    exact absurd this (by norm_num)

end MagicSquares
