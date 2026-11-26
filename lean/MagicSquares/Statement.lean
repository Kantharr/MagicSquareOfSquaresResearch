import Mathlib

/-!
# The magic square of squares problem: statement

`FormalConjecturesStatement` is the open problem exactly as stated in
google-deepmind/formal-conjectures, file
`FormalConjectures/Wikipedia/MagicSquares.lean`, theorem
`MagicSquares.exists_magic_square_squares` (Apache License 2.0, copied
2026-11-26). The body is copied verbatim; only the name is ours.

We then give our own vocabulary (`IsMagic`, `IsMagicSquareOfSquares`) in the
paper's terms and prove it says the same thing (`formalConjectures_iff`), so
every result in this project is checked against the community wording.

Cells are indexed `m i j` with `i` the row and `j` the column, both `0, 1, 2`.
The paper's labels are
```
a b c     m 0 0  m 0 1  m 0 2
d e f  =  m 1 0  m 1 1  m 1 2
g h i     m 2 0  m 2 1  m 2 2
```
-/

namespace MagicSquares

open Finset

/-- The open problem, verbatim from formal-conjectures (see the module doc). -/
def FormalConjecturesStatement : Prop :=
    ∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ,
       m.Injective2 ∧
       (∀ i j, 0 < (m i j) ∧ IsSquare (m i j)) ∧
       (∀ i, ∑ j, m i j = t) ∧
       (∀ j, ∑ i, m i j = t) ∧
       m 0 0 + m 1 1 + m 2 2 = t ∧
       m 0 2 + m 1 1 + m 2 0 = t

/-- `m` is a `3 × 3` magic square with magic sum `t`: the three rows, the three
columns and both diagonals all sum to `t`. Defined over any additive commutative
monoid so the same notion serves for `ℕ` and `ℤ`. -/
structure IsMagic {α : Type*} [AddCommMonoid α] (m : Fin 3 → Fin 3 → α) (t : α) : Prop where
  row : ∀ i, ∑ j, m i j = t
  col : ∀ j, ∑ i, m i j = t
  diag : m 0 0 + m 1 1 + m 2 2 = t
  antidiag : m 0 2 + m 1 1 + m 2 0 = t

/-- A magic square of squares: nine distinct positive perfect squares forming a
magic square (with some magic sum, which is not required to be a square). -/
def IsMagicSquareOfSquares (m : Fin 3 → Fin 3 → ℕ) : Prop :=
  m.Injective2 ∧ (∀ i j, 0 < m i j ∧ IsSquare (m i j)) ∧ ∃ t, IsMagic m t

/-- Our formulation agrees with the formal-conjectures statement. -/
theorem formalConjectures_iff :
    FormalConjecturesStatement ↔ ∃ m, IsMagicSquareOfSquares m := by
  constructor
  · rintro ⟨m, t, hinj, hsq, hrow, hcol, hd, ha⟩
    exact ⟨m, hinj, hsq, t, ⟨hrow, hcol, hd, ha⟩⟩
  · rintro ⟨m, hinj, hsq, t, ⟨hrow, hcol, hd, ha⟩⟩
    exact ⟨m, t, hinj, hsq, hrow, hcol, hd, ha⟩

/-- Expanded form of the eight line equations, for `omega` and `linarith`. -/
theorem IsMagic.lines {α : Type*} [AddCommMonoid α] {m : Fin 3 → Fin 3 → α} {t : α}
    (h : IsMagic m t) :
    m 0 0 + m 0 1 + m 0 2 = t ∧ m 1 0 + m 1 1 + m 1 2 = t ∧
    m 2 0 + m 2 1 + m 2 2 = t ∧
    m 0 0 + m 1 0 + m 2 0 = t ∧ m 0 1 + m 1 1 + m 2 1 = t ∧
    m 0 2 + m 1 2 + m 2 2 = t ∧
    m 0 0 + m 1 1 + m 2 2 = t ∧ m 0 2 + m 1 1 + m 2 0 = t := by
  have r0 := h.row 0; have r1 := h.row 1; have r2 := h.row 2
  have c0 := h.col 0; have c1 := h.col 1; have c2 := h.col 2
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
  exact ⟨r0, r1, r2, c0, c1, c2, h.diag, h.antidiag⟩

end MagicSquares
