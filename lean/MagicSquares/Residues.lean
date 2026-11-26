import MagicSquares.Local

/-!
# Residues modulo `7` and `11`: the remark after `prop:local`

Read modulo any `p`, the nine entries of a magic square are the Lucas array
(`rem:lucas`) of `X = a - e`, `Y = b - e`, `Z = e` (`IsMagic.lucas_zmod`). Running through
all `(X, Y, Z)` modulo `7` and modulo `11` for which the nine cells are squares
(`mod7_check`, `mod11_check`, both kernel-evaluated by `decide +kernel`) gives:

* `not_seven_dvd_centre`: `7` never divides the centre of a primitive magic square of
  squares (it can divide other entries);
* `not_eleven_dvd`: `11` divides no entry.

Only the line equations, squareness and primitivity are used; distinctness and
positivity are not needed.
-/

namespace MagicSquares

open Finset

/-- The nine entries modulo `p` are the Lucas array of `X = a - e`, `Y = b - e`, `Z = e`. -/
theorem IsMagic.lucas_zmod {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (h : IsMagic m t) (p : ℕ) :
    ∃ X Y Z : ZMod p, (m 1 1 : ZMod p) = Z ∧
      (m 0 0 : ZMod p) = Z + X ∧ (m 0 1 : ZMod p) = Z + Y ∧
      (m 0 2 : ZMod p) = Z - X - Y ∧ (m 1 0 : ZMod p) = Z - 2 * X - Y ∧
      (m 1 2 : ZMod p) = Z + 2 * X + Y ∧ (m 2 0 : ZMod p) = Z + X + Y ∧
      (m 2 1 : ZMod p) = Z - Y ∧ (m 2 2 : ZMod p) = Z - X := by
  obtain ⟨r0, -, -, c0, -, -, -, -⟩ := h.lines
  have ht := h.sum_eq_three_mul_centre
  obtain ⟨p1, p2, p3, p4⟩ := h.pairs
  have z : ∀ {a b : ℕ}, a = b → (a : ZMod p) = b := fun h => by rw [h]
  have r0 := z r0; have c0 := z c0; have ht := z ht
  have p1 := z p1; have p2 := z p2; have p3 := z p3; have p4 := z p4
  push_cast at r0 c0 ht p1 p2 p3 p4
  refine ⟨m 0 0 - m 1 1, m 0 1 - m 1 1, m 1 1, rfl, by ring, by ring,
    by linear_combination r0 + ht, by linear_combination c0 + 2 * ht - p3 + r0,
    by linear_combination p4 - c0 - 2 * ht + p3 - r0, by linear_combination p3 - r0 - ht,
    by linear_combination p2, by linear_combination p1⟩

/-- A square read modulo `p` lies in any set containing every residue square. -/
theorem cast_mem_of_isSquare {p n : ℕ} {S : Finset (ZMod p)} (hS : ∀ a : ZMod p, a ^ 2 ∈ S)
    (h : IsSquare n) : (n : ZMod p) ∈ S := by
  obtain ⟨r, rfl⟩ := h
  rw [Nat.cast_mul, ← sq]
  exact hS r

/-- If all nine entries vanish modulo the prime `p`, the square is not primitive. -/
theorem not_isPrimitive_of_zmod {m : Fin 3 → Fin 3 → ℕ} {p : ℕ} (hp : p.Prime)
    (h : ∀ i j, (m i j : ZMod p) = 0) : ¬ IsPrimitive m :=
  fun hprim => hprim p hp fun i j => (ZMod.natCast_eq_zero_iff _ _).mp (h i j)

/-- Residue squares modulo `7`. -/
def sqRes7 : Finset (ZMod 7) := {0, 1, 2, 4}

theorem sq_mem_sqRes7 (a : ZMod 7) : a ^ 2 ∈ sqRes7 := by revert a; decide

/-- Modulo `7`: if the nine Lucas cells are squares and the centre is `0`, every cell is
`0`. -/
theorem mod7_check : ∀ X Y Z : ZMod 7,
    Z + X ∈ sqRes7 → Z + Y ∈ sqRes7 → Z - X - Y ∈ sqRes7 → Z - 2 * X - Y ∈ sqRes7 →
    Z + 2 * X + Y ∈ sqRes7 → Z + X + Y ∈ sqRes7 → Z - Y ∈ sqRes7 → Z - X ∈ sqRes7 →
    Z = 0 →
    Z + X = 0 ∧ Z + Y = 0 ∧ Z - X - Y = 0 ∧ Z - 2 * X - Y = 0 ∧
      Z + 2 * X + Y = 0 ∧ Z + X + Y = 0 ∧ Z - Y = 0 ∧ Z - X = 0 := by
  decide +kernel

/-- Residue squares modulo `11`. -/
def sqRes11 : Finset (ZMod 11) := {0, 1, 3, 4, 5, 9}

theorem sq_mem_sqRes11 (a : ZMod 11) : a ^ 2 ∈ sqRes11 := by revert a; decide

-- The larger instance budget only lets elaboration find the `Decidable` instance for
-- this long statement; the check itself is still evaluated by the kernel.
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- Modulo `11`: if the nine Lucas cells are squares and one of them is `0`, all are. -/
theorem mod11_check : ∀ X Y Z : ZMod 11,
    Z + X ∈ sqRes11 → Z + Y ∈ sqRes11 → Z - X - Y ∈ sqRes11 → Z - 2 * X - Y ∈ sqRes11 →
    Z ∈ sqRes11 → Z + 2 * X + Y ∈ sqRes11 → Z + X + Y ∈ sqRes11 → Z - Y ∈ sqRes11 →
    Z - X ∈ sqRes11 →
    (Z + X = 0 ∨ Z + Y = 0 ∨ Z - X - Y = 0 ∨ Z - 2 * X - Y = 0 ∨ Z = 0 ∨
      Z + 2 * X + Y = 0 ∨ Z + X + Y = 0 ∨ Z - Y = 0 ∨ Z - X = 0) →
    Z + X = 0 ∧ Z + Y = 0 ∧ Z - X - Y = 0 ∧ Z - 2 * X - Y = 0 ∧ Z = 0 ∧
      Z + 2 * X + Y = 0 ∧ Z + X + Y = 0 ∧ Z - Y = 0 ∧ Z - X = 0 := by
  decide +kernel

/-- `7` does not divide the centre of a primitive magic square of squares. -/
theorem not_seven_dvd_centre {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hmag : IsMagic m t)
    (hsq : ∀ i j, IsSquare (m i j)) (hprim : IsPrimitive m) : ¬ 7 ∣ m 1 1 := by
  intro h7
  obtain ⟨X, Y, Z, e11, e00, e01, e02, e10, e12, e20, e21, e22⟩ := hmag.lucas_zmod 7
  have s : ∀ i j, (m i j : ZMod 7) ∈ sqRes7 := fun i j =>
    cast_mem_of_isSquare sq_mem_sqRes7 (hsq i j)
  have hZ : Z = 0 := by rw [← e11]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h7
  have := mod7_check X Y Z (e00 ▸ s 0 0) (e01 ▸ s 0 1) (e02 ▸ s 0 2) (e10 ▸ s 1 0)
    (e12 ▸ s 1 2) (e20 ▸ s 2 0) (e21 ▸ s 2 1) (e22 ▸ s 2 2) hZ
  obtain ⟨z00, z01, z02, z10, z12, z20, z21, z22⟩ := this
  apply not_isPrimitive_of_zmod (by norm_num : Nat.Prime 7) _ hprim
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | rw [e00]; exact z00 | rw [e01]; exact z01 | rw [e02]; exact z02
    | rw [e10]; exact z10 | rw [e11]; exact hZ | rw [e12]; exact z12
    | rw [e20]; exact z20 | rw [e21]; exact z21 | rw [e22]; exact z22

/-- `11` divides no entry of a primitive magic square of squares. -/
theorem not_eleven_dvd {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hmag : IsMagic m t)
    (hsq : ∀ i j, IsSquare (m i j)) (hprim : IsPrimitive m) (i j : Fin 3) :
    ¬ 11 ∣ m i j := by
  intro h11
  obtain ⟨X, Y, Z, e11, e00, e01, e02, e10, e12, e20, e21, e22⟩ := hmag.lucas_zmod 11
  have s : ∀ i j, (m i j : ZMod 11) ∈ sqRes11 := fun i j =>
    cast_mem_of_isSquare sq_mem_sqRes11 (hsq i j)
  have h0 : (m i j : ZMod 11) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h11
  have hor : Z + X = 0 ∨ Z + Y = 0 ∨ Z - X - Y = 0 ∨ Z - 2 * X - Y = 0 ∨ Z = 0 ∨
      Z + 2 * X + Y = 0 ∨ Z + X + Y = 0 ∨ Z - Y = 0 ∨ Z - X = 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 <;>
      [rw [e00] at h0; rw [e01] at h0; rw [e02] at h0; rw [e10] at h0; rw [e11] at h0;
        rw [e12] at h0; rw [e20] at h0; rw [e21] at h0; rw [e22] at h0] <;>
      simp only [h0, true_or, or_true]
  obtain ⟨z00, z01, z02, z10, z11, z12, z20, z21, z22⟩ :=
    mod11_check X Y Z (e00 ▸ s 0 0) (e01 ▸ s 0 1) (e02 ▸ s 0 2) (e10 ▸ s 1 0)
      (e11 ▸ s 1 1) (e12 ▸ s 1 2) (e20 ▸ s 2 0) (e21 ▸ s 2 1) (e22 ▸ s 2 2) hor
  apply not_isPrimitive_of_zmod (by norm_num : Nat.Prime 11) _ hprim
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | rw [e00]; exact z00 | rw [e01]; exact z01 | rw [e02]; exact z02
    | rw [e10]; exact z10 | rw [e11]; exact z11 | rw [e12]; exact z12
    | rw [e20]; exact z20 | rw [e21]; exact z21 | rw [e22]; exact z22

/-- `not_seven_dvd_centre` for a magic square of squares. -/
theorem IsMagicSquareOfSquares.not_seven_dvd_centre {m : Fin 3 → Fin 3 → ℕ}
    (hm : IsMagicSquareOfSquares m) (hprim : IsPrimitive m) : ¬ 7 ∣ m 1 1 := by
  obtain ⟨-, hsq, t, ht⟩ := hm
  exact MagicSquares.not_seven_dvd_centre ht (fun i j => (hsq i j).2) hprim

/-- `not_eleven_dvd` for a magic square of squares. -/
theorem IsMagicSquareOfSquares.not_eleven_dvd {m : Fin 3 → Fin 3 → ℕ}
    (hm : IsMagicSquareOfSquares m) (hprim : IsPrimitive m) (i j : Fin 3) : ¬ 11 ∣ m i j := by
  obtain ⟨-, hsq, t, ht⟩ := hm
  exact MagicSquares.not_eleven_dvd ht (fun i j => (hsq i j).2) hprim i j

end MagicSquares
