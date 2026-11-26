import MagicSquares.Triangles

/-!
# `prop:toprow`: a magic square is determined by its top row

* `toprow_iff`: an integer `3 × 3` array is magic iff `3 ∣ a + b + c` and it equals
  `topGrid a b c`, the array of `prop:toprow` built from its top row `a, b, c`.
* `finrank_magicSubmodule`: over `ℚ` the `3 × 3` magic squares form a vector space of
  dimension `3` ("the `3 × 3` magic squares form a `3`-dimensional space").
* `lucas_iff`, `lucasGrid_injective`, `lucasGrid_pairs`: `rem:lucas`, the Lucas form
  `z + x, z + y, ... ` of every integer magic square, with unique parameters.
* `exists_iff_toprow`: a magic square of squares is the same as a triple `A², B², C²`
  with `3 ∣ A² + B² + C²` for which the nine entries of `topGrid A² B² C²` are distinct
  positive squares.
-/

namespace MagicSquares

/-! ## Over `ℤ` -/

/-- The array of `prop:toprow` with top row `a, b, c` (exact when `3 ∣ a + b + c`). -/
def topGrid (a b c : ℤ) : Fin 3 → Fin 3 → ℤ :=
  grid a b c ((b + 4 * c - 2 * a) / 3) ((a + b + c) / 3) ((4 * a + b - 2 * c) / 3)
    ((2 * a + 2 * b - c) / 3) ((2 * a + 2 * c - b) / 3) ((2 * b + 2 * c - a) / 3)

theorem topGrid_isMagic {a b c : ℤ} (h : 3 ∣ a + b + c) :
    IsMagic (topGrid a b c) (a + b + c) where
  row i := by
    fin_cases i <;> simp only [topGrid, grid, Fin.sum_univ_three] <;> simp <;> omega
  col j := by
    fin_cases j <;> simp only [topGrid, grid, Fin.sum_univ_three] <;> simp <;> omega
  diag := by simp only [topGrid, grid]; simp; omega
  antidiag := by simp only [topGrid, grid]; simp; omega

/-- `prop:toprow` over `ℤ`. -/
theorem toprow_iff (m : Fin 3 → Fin 3 → ℤ) :
    (∃ t, IsMagic m t) ↔ 3 ∣ m 0 0 + m 0 1 + m 0 2 ∧ m = topGrid (m 0 0) (m 0 1) (m 0 2) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨r0, r1, r2, c0, c1, c2, d, a⟩ := ht.lines
    have h3 := ht.sum_eq_three_mul_centre_int
    refine ⟨⟨m 1 1, by omega⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp only [topGrid, grid] <;> simp <;> omega
  · rintro ⟨h3, hm⟩
    have h := topGrid_isMagic h3
    rw [← hm] at h
    exact ⟨_, h⟩

/-! ## `rem:lucas`: the Lucas form -/

/-- The array of `rem:lucas`: centre `z`, and `a = z + x`, `b = z + y`. -/
def lucasGrid (x y z : ℤ) : Fin 3 → Fin 3 → ℤ :=
  grid (z + x) (z + y) (z - x - y) (z - 2 * x - y) z (z + 2 * x + y) (z + x + y) (z - y) (z - x)

theorem lucasGrid_isMagic (x y z : ℤ) : IsMagic (lucasGrid x y z) (3 * z) where
  row i := by fin_cases i <;> simp [lucasGrid, grid, Fin.sum_univ_three] <;> ring
  col j := by fin_cases j <;> simp [lucasGrid, grid, Fin.sum_univ_three] <;> ring
  diag := by simp [lucasGrid, grid]; ring
  antidiag := by simp [lucasGrid, grid]; ring

/-- `rem:lucas`: every integer magic square has the Lucas form, with `z = e`, `x = a - e`,
`y = b - e`; conversely every Lucas array is magic. -/
theorem lucas_iff (m : Fin 3 → Fin 3 → ℤ) :
    (∃ t, IsMagic m t) ↔ m = lucasGrid (m 0 0 - m 1 1) (m 0 1 - m 1 1) (m 1 1) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨r0, r1, r2, c0, c1, c2, d, a⟩ := ht.lines
    have h3 := ht.sum_eq_three_mul_centre_int
    funext i j
    fin_cases i <;> fin_cases j <;> simp [lucasGrid, grid] <;> omega
  · intro hm
    have h := lucasGrid_isMagic (m 0 0 - m 1 1) (m 0 1 - m 1 1) (m 1 1)
    rw [← hm] at h
    exact ⟨_, h⟩

/-- The Lucas parameters are unique. -/
theorem lucasGrid_injective {x y z x' y' z' : ℤ}
    (h : lucasGrid x y z = lucasGrid x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp only [lucasGrid, grid] at h00 h01 h11
  simp at h00 h01 h11
  omega

/-- The four pairs through the centre of a Lucas array are `z ± x`, `z ± y`, `z ∓ (x + y)`
and `z ∓ (2x + y)`: they lie at distances `|x|`, `|y|`, `|x + y|`, `|2x + y|` (the steps)
from the centre. -/
theorem lucasGrid_pairs (x y z : ℤ) :
    lucasGrid x y z 0 0 - z = x ∧ lucasGrid x y z 2 2 - z = -x ∧
    lucasGrid x y z 0 1 - z = y ∧ lucasGrid x y z 2 1 - z = -y ∧
    lucasGrid x y z 0 2 - z = -(x + y) ∧ lucasGrid x y z 2 0 - z = x + y ∧
    lucasGrid x y z 1 0 - z = -(2 * x + y) ∧ lucasGrid x y z 1 2 - z = 2 * x + y := by
  simp [lucasGrid, grid]
  omega

/-! ## Over `ℚ`: a `3`-dimensional space -/

/-- The `3 × 3` magic squares with rational entries, as a subspace of all arrays. -/
def magicSubmodule : Submodule ℚ (Fin 3 → Fin 3 → ℚ) where
  carrier := {m | ∃ t, IsMagic m t}
  add_mem' := by
    rintro m m' ⟨t, ht⟩ ⟨t', ht'⟩
    refine ⟨t + t', ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, ht.row i, ht'.row i]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, ht.col j, ht'.col j]
    · simp only [Pi.add_apply]; linarith [ht.diag, ht'.diag]
    · simp only [Pi.add_apply]; linarith [ht.antidiag, ht'.antidiag]
  zero_mem' := ⟨0, ⟨fun _ => by simp, fun _ => by simp, by simp, by simp⟩⟩
  smul_mem' := by
    rintro r m ⟨t, ht⟩
    refine ⟨r * t, ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ht.row i]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ht.col j]
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [← ht.diag]; ring
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [← ht.antidiag]; ring

/-- The array of `prop:toprow` over `ℚ`. -/
def topGridQ (a b c : ℚ) : Fin 3 → Fin 3 → ℚ :=
  grid a b c ((b + 4 * c - 2 * a) / 3) ((a + b + c) / 3) ((4 * a + b - 2 * c) / 3)
    ((2 * a + 2 * b - c) / 3) ((2 * a + 2 * c - b) / 3) ((2 * b + 2 * c - a) / 3)

theorem topGridQ_isMagic (a b c : ℚ) : IsMagic (topGridQ a b c) (a + b + c) where
  row i := by fin_cases i <;> simp [topGridQ, grid, Fin.sum_univ_three] <;> ring
  col j := by fin_cases j <;> simp [topGridQ, grid, Fin.sum_univ_three] <;> ring
  diag := by simp [topGridQ, grid]; ring
  antidiag := by simp [topGridQ, grid]; ring

theorem eq_topGridQ {m : Fin 3 → Fin 3 → ℚ} {t : ℚ} (ht : IsMagic m t) :
    m = topGridQ (m 0 0) (m 0 1) (m 0 2) := by
  obtain ⟨r0, r1, r2, c0, c1, c2, d, a⟩ := ht.lines
  funext i j
  fin_cases i <;> fin_cases j <;> simp [topGridQ, grid] <;> linarith

/-- The top row identifies the magic squares with `ℚ³`. -/
noncomputable def magicEquiv : magicSubmodule ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun m := ![m.1 0 0, m.1 0 1, m.1 0 2]
  map_add' m m' := by ext i; fin_cases i <;> rfl
  map_smul' r m := by ext i; fin_cases i <;> rfl
  invFun v := ⟨topGridQ (v 0) (v 1) (v 2), ⟨_, topGridQ_isMagic _ _ _⟩⟩
  left_inv m := by
    obtain ⟨t, ht⟩ := m.2
    apply Subtype.ext
    simp only
    rw [eq_topGridQ ht]
    rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- The `3 × 3` magic squares form a `3`-dimensional space. -/
theorem finrank_magicSubmodule : Module.finrank ℚ magicSubmodule = 3 := by
  rw [magicEquiv.finrank_eq, Module.finrank_fin_fun]

/-! ## Magic squares of squares in terms of the top row -/

theorem isMagic_cast {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (h : IsMagic m t) :
    IsMagic (fun i j => (m i j : ℤ)) (t : ℤ) where
  row i := by rw [← h.row i]; push_cast; rfl
  col j := by rw [← h.col j]; push_cast; rfl
  diag := by rw [← h.diag]; push_cast; rfl
  antidiag := by rw [← h.antidiag]; push_cast; rfl

theorem isSquare_toNat {P : ℤ} (hP : 0 < P) (h : IsSquare P) : IsSquare P.toNat := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r.natAbs, ?_⟩
  have : ((P.toNat : ℕ) : ℤ) = ((r.natAbs * r.natAbs : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hP.le, hr]; push_cast; rw [abs_mul_abs_self]
  exact_mod_cast this

/-- `prop:toprow`, last sentence: a magic square of squares is the same as a triple of
squares `A², B², C²` with `3 ∣ A² + B² + C²` for which the nine entries of
`topGrid A² B² C²` are distinct positive squares. -/
theorem exists_iff_toprow :
    (∃ m, IsMagicSquareOfSquares m) ↔
      ∃ A B C : ℕ, 3 ∣ (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 ∧
        (topGrid ((A : ℤ) ^ 2) ((B : ℤ) ^ 2) ((C : ℤ) ^ 2)).Injective2 ∧
        ∀ i j, 0 < topGrid ((A : ℤ) ^ 2) ((B : ℤ) ^ 2) ((C : ℤ) ^ 2) i j ∧
          IsSquare (topGrid ((A : ℤ) ^ 2) ((B : ℤ) ^ 2) ((C : ℤ) ^ 2) i j) := by
  constructor
  · rintro ⟨m, hinj, hsq, t, ht⟩
    obtain ⟨A, hA⟩ := (hsq 0 0).2
    obtain ⟨B, hB⟩ := (hsq 0 1).2
    obtain ⟨C, hC⟩ := (hsq 0 2).2
    set M : Fin 3 → Fin 3 → ℤ := fun i j => (m i j : ℤ) with hM
    obtain ⟨h3, htop⟩ := (toprow_iff M).mp ⟨_, isMagic_cast ht⟩
    have eA : M 0 0 = (A : ℤ) ^ 2 := by simp [hM, hA, sq]
    have eB : M 0 1 = (B : ℤ) ^ 2 := by simp [hM, hB, sq]
    have eC : M 0 2 = (C : ℤ) ^ 2 := by simp [hM, hC, sq]
    rw [eA, eB, eC] at h3 htop
    refine ⟨A, B, C, h3, ?_, ?_⟩
    · rw [← htop]
      intro i₁ i₂ j₁ j₂ h
      exact hinj (by simpa [hM] using h)
    · rw [← htop]
      intro i j
      obtain ⟨hpos, r, hr⟩ := hsq i j
      exact ⟨by simp [hM]; exact hpos, ⟨r, by simp [hM, hr]⟩⟩
  · rintro ⟨A, B, C, h3, hinj, hsq⟩
    set G := topGrid ((A : ℤ) ^ 2) ((B : ℤ) ^ 2) ((C : ℤ) ^ 2) with hG
    have hGm := topGrid_isMagic h3
    rw [← hG] at hGm
    have hcast : ∀ i j, (((G i j).toNat : ℕ) : ℤ) = G i j :=
      fun i j => Int.toNat_of_nonneg (hsq i j).1.le
    refine ⟨fun i j => (G i j).toNat, ?_, ?_, ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2).toNat, ?_⟩
    · intro i₁ i₂ j₁ j₂ h
      apply hinj
      rw [← hcast i₁ j₁, ← hcast i₂ j₂]
      exact congrArg _ h
    · intro i j
      refine ⟨?_, isSquare_toNat (hsq i j).1 (hsq i j).2⟩
      show 0 < (G i j).toNat
      have := (hsq i j).1
      omega
    · have hT : 0 ≤ (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 := by positivity
      have key : ∀ (x y z : Fin 3 × Fin 3),
          G x.1 x.2 + G y.1 y.2 + G z.1 z.2 = (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 →
          (G x.1 x.2).toNat + (G y.1 y.2).toNat + (G z.1 z.2).toNat =
            ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2).toNat := by
        intro x y z h
        have := hcast x.1 x.2
        have := hcast y.1 y.2
        have := hcast z.1 z.2
        omega
      refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
      · have := hGm.row i
        simp only [Fin.sum_univ_three] at this ⊢
        exact key (i, 0) (i, 1) (i, 2) this
      · have := hGm.col j
        simp only [Fin.sum_univ_three] at this ⊢
        exact key (0, j) (1, j) (2, j) this
      · exact key (0, 0) (1, 1) (2, 2) hGm.diag
      · exact key (0, 2) (1, 1) (2, 0) hGm.antidiag

end MagicSquares
