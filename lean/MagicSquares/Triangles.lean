import MagicSquares.Centre

/-!
# Reduction to right triangles: `lem:ap` and `thm:main`

For `E : ℕ`, `T(E)` is the set of leg products `p q` of right triangles with
integer legs `p > q > 0` and hypotenuse `E` (`InT E n` means `n ∈ T(E)`).

* `InT.squares`, `inT_of_squares`: `lem:ap` (with the key identity
  `E² ± 2pq = (p ± q)²`).
* `G E r s`: the array `G(E; r, s)` of the paper.
* `G_isMagicSquareOfSquares`, `exists_of_isMagicSquareOfSquares`, `main`:
  `thm:main`. A magic square of nine distinct positive squares with centre `E²`
  exists iff there are `r ≠ s`, both positive, with `s, r, r + s, r + 2s ∈ T(E)`;
  then `G E r s` is one.
* `formalConjectures_iff_triangles`: the open problem restated through `thm:main`.

The paper's theorem assumes `E > 0`; here `E` is arbitrary (for `E = 0` both
sides are false).
-/

namespace MagicSquares

/-- `n ∈ T(E)`: `n = p q` for some `p > q > 0` with `p² + q² = E²`. -/
def InT (E n : ℕ) : Prop := ∃ p q : ℕ, q < p ∧ 0 < q ∧ p ^ 2 + q ^ 2 = E ^ 2 ∧ n = p * q

theorem InT.pos {E n : ℕ} (h : InT E n) : 0 < n := by
  obtain ⟨p, q, hqp, hq, -, rfl⟩ := h
  exact Nat.mul_pos (by omega) hq

/-- `lem:ap`, forward direction (via `eq:key`): if `n ∈ T(E)` then `E² - 2n` and
`E² + 2n` are squares of positive integers. -/
theorem InT.squares {E n : ℕ} (h : InT E n) :
    ∃ X Y : ℕ, 0 < X ∧ X ^ 2 + 2 * n = E ^ 2 ∧ E ^ 2 + 2 * n = Y ^ 2 := by
  obtain ⟨p, q, hqp, hq, hE, rfl⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hqp
  refine ⟨d + 1, 2 * q + d + 1, by omega, ?_, ?_⟩
  · rw [← hE]; ring
  · rw [← hE]; ring

/-- `lem:ap`, converse direction: if `E² - δ = X²` and `E² + δ = Y²` with
`X, δ > 0`, then `δ` is even and `δ / 2 ∈ T(E)`. -/
theorem inT_of_squares {E X Y δ : ℕ} (hX : 0 < X) (hδ : 0 < δ)
    (h1 : X ^ 2 + δ = E ^ 2) (h2 : E ^ 2 + δ = Y ^ 2) :
    ∃ n, δ = 2 * n ∧ InT E n := by
  have hXY : X < Y := by
    by_contra hle
    have := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
    omega
  have hev : Even (X + Y) := by
    have h3 : Even (X ^ 2 + Y ^ 2) := ⟨E ^ 2, by omega⟩
    rw [Nat.even_add, Nat.even_pow' two_ne_zero, Nat.even_pow' two_ne_zero] at h3
    exact Nat.even_add.mpr h3
  obtain ⟨k, hk⟩ := hev
  obtain ⟨q, rfl⟩ : ∃ q, Y = X + 2 * q := ⟨k - X, by omega⟩
  have hδq : δ = 2 * ((X + q) * q) := by nlinarith
  refine ⟨(X + q) * q, hδq, X + q, q, by omega, by omega, ?_, rfl⟩
  nlinarith

/-- One pair through the centre: two distinct positive squares `P, Q` with
`P + Q = 2E²` are `E² ± 2n` for some `n ∈ T(E)`. -/
theorem pair_step {E P Q : ℕ} (hsum : P + Q = 2 * E ^ 2) (hne : P ≠ Q)
    (hP : 0 < P ∧ IsSquare P) (hQ : 0 < Q ∧ IsSquare Q) :
    ∃ n, InT E n ∧ (P = E ^ 2 + 2 * n ∨ P + 2 * n = E ^ 2) := by
  obtain ⟨hP0, X, hX⟩ := hP
  obtain ⟨hQ0, Y, hY⟩ := hQ
  have hX0 : 0 < X := Nat.pos_of_ne_zero (by rintro rfl; simp at hX; omega)
  have hY0 : 0 < Y := Nat.pos_of_ne_zero (by rintro rfl; simp at hY; omega)
  rw [← sq] at hX hY
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨n, hn, hT⟩ := inT_of_squares (E := E) (X := X) (Y := Y) (δ := E ^ 2 - P)
      hX0 (by omega) (by omega) (by omega)
    exact ⟨n, hT, Or.inr (by omega)⟩
  · obtain ⟨n, hn, hT⟩ := inT_of_squares (E := E) (X := Y) (Y := X) (δ := P - E ^ 2)
      hY0 (by omega) (by omega) (by omega)
    exact ⟨n, hT, Or.inl (by omega)⟩

/-! ## The array `G(E; r, s)` -/

/-- The `3 × 3` array with rows `a b c`, `d e f`, `g h i`. -/
def grid {α : Type*} (a b c d e f g h i : α) : Fin 3 → Fin 3 → α :=
  ![![a, b, c], ![d, e, f], ![g, h, i]]

theorem grid_forall {α : Type*} {P : α → Prop} {a b c d e f g h i : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) (hf : P f) (hg : P g)
    (hh : P h) (hi : P i) : ∀ k l, P (grid a b c d e f g h i k l) := by
  intro k l
  fin_cases k <;> fin_cases l <;> assumption

section Generic

variable {a b c d e f g h i r s : ℕ}

/-- The Lucas array with centre `e` and steps `2s, 2r, 2(r+s), 2(r+2s)` is magic. -/
theorem grid_magic
    (ha : a = e + 2 * s) (hi : i + 2 * s = e) (hb : b = e + 2 * r) (hh : h + 2 * r = e)
    (hg : g = e + 2 * (r + s)) (hc : c + 2 * (r + s) = e)
    (hf : f = e + 2 * (r + 2 * s)) (hd : d + 2 * (r + 2 * s) = e) :
    IsMagic (grid a b c d e f g h i) (3 * e) where
  row k := by fin_cases k <;> simp [grid, Fin.sum_univ_three] <;> omega
  col k := by fin_cases k <;> simp [grid, Fin.sum_univ_three] <;> omega
  diag := by simp [grid]; omega
  antidiag := by simp [grid]; omega

/-- Its nine entries are distinct when `r, s > 0` and `r ≠ s`. -/
theorem grid_injective
    (ha : a = e + 2 * s) (hi : i + 2 * s = e) (hb : b = e + 2 * r) (hh : h + 2 * r = e)
    (hg : g = e + 2 * (r + s)) (hc : c + 2 * (r + s) = e)
    (hf : f = e + 2 * (r + 2 * s)) (hd : d + 2 * (r + 2 * s) = e)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    (grid a b c d e f g h i).Injective2 := by
  intro k₁ k₂ l₁ l₂ hkl
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases l₁ <;> fin_cases l₂ <;>
    simp [grid] at hkl ⊢ <;> omega

end Generic

/-- `G(E; r, s)`: centre `E²`, pairs `E² ± 2s`, `E² ± 2r`, `E² ∓ 2(r+s)`, `E² ∓ 2(r+2s)`. -/
def G (E r s : ℕ) : Fin 3 → Fin 3 → ℕ :=
  grid (E ^ 2 + 2 * s) (E ^ 2 + 2 * r) (E ^ 2 - 2 * (r + s))
    (E ^ 2 - 2 * (r + 2 * s)) (E ^ 2) (E ^ 2 + 2 * (r + 2 * s))
    (E ^ 2 + 2 * (r + s)) (E ^ 2 - 2 * r) (E ^ 2 - 2 * s)

theorem G_centre (E r s : ℕ) : G E r s 1 1 = E ^ 2 := rfl

theorem sq_entry {N X : ℕ} (h : N = X ^ 2) (hpos : 0 < N) : 0 < N ∧ IsSquare N :=
  ⟨hpos, X, h.trans (sq X)⟩

/-- `thm:main`, the direction "triangles ⇒ square": `G(E; r, s)` is a magic square
of nine distinct positive squares with centre `E²`. -/
theorem G_isMagicSquareOfSquares {E r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (h1 : InT E s) (h2 : InT E r) (h3 : InT E (r + s)) (h4 : InT E (r + 2 * s)) :
    IsMagicSquareOfSquares (G E r s) := by
  obtain ⟨X1, Y1, hX1, hX1e, hY1e⟩ := h1.squares
  obtain ⟨X2, Y2, hX2, hX2e, hY2e⟩ := h2.squares
  obtain ⟨X3, Y3, hX3, hX3e, hY3e⟩ := h3.squares
  obtain ⟨X4, Y4, hX4, hX4e, hY4e⟩ := h4.squares
  have p1 := pow_pos hX1 2
  have p2 := pow_pos hX2 2
  have p3 := pow_pos hX3 2
  have p4 := pow_pos hX4 2
  refine ⟨?_, ?_, 3 * E ^ 2, ?_⟩
  · exact grid_injective rfl (by omega) rfl (by omega) rfl (by omega) rfl (by omega) hr hs hrs
  · exact grid_forall (P := fun x => 0 < x ∧ IsSquare x)
      (sq_entry (X := Y1) (by omega) (by omega)) (sq_entry (X := Y2) (by omega) (by omega))
      (sq_entry (X := X3) (by omega) (by omega)) (sq_entry (X := X4) (by omega) (by omega))
      (sq_entry (X := E) rfl (by omega)) (sq_entry (X := Y4) (by omega) (by omega))
      (sq_entry (X := Y3) (by omega) (by omega)) (sq_entry (X := X2) (by omega) (by omega))
      (sq_entry (X := X1) (by omega) (by omega))
  · exact grid_magic rfl (by omega) rfl (by omega) rfl (by omega) rfl (by omega)

/-- Assemble the conclusion of `thm:main` from four elements of `T(E)` once we
know which plays the role of `s, r, r + s, r + 2s`. -/
theorem pick {E c d r s : ℕ} (hs : InT E s) (hr : InT E r) (hc : InT E c)
    (hd : InT E d) (hc' : r + s = c) (hd' : r + 2 * s = d)
    (hr0 : 0 < r) (hs0 : 0 < s) (hrs : r ≠ s) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r ≠ s ∧
      InT E s ∧ InT E r ∧ InT E (r + s) ∧ InT E (r + 2 * s) :=
  ⟨r, s, hr0, hs0, hrs, hs, hr, hc' ▸ hc, hd' ▸ hd⟩

/-- `thm:main`, the direction "square ⇒ triangles". The four pairs through the
centre are `E² ± 2nₖ` with `nₖ ∈ T(E)` (`pair_step`); the line equations force
`{n₁, n₂, n₃, n₄} = {s, r, r + s, r + 2s}`, in one of four arrangements according
to the signs (the paper's four cases on `v`, together with their mirror images
under the 180° rotation), and distinctness of the entries gives `r ≠ s`. -/
theorem exists_of_isMagicSquareOfSquares {E : ℕ} {m : Fin 3 → Fin 3 → ℕ}
    (hm : IsMagicSquareOfSquares m) (hc : m 1 1 = E ^ 2) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r ≠ s ∧
      InT E s ∧ InT E r ∧ InT E (r + s) ∧ InT E (r + 2 * s) := by
  obtain ⟨hinj, hsq, t, ht⟩ := hm
  have hne : ∀ {k₁ l₁ k₂ l₂ : Fin 3}, ¬ (k₁ = k₂ ∧ l₁ = l₂) → m k₁ l₁ ≠ m k₂ l₂ :=
    fun h e => h (hinj e)
  obtain ⟨e1, e2, e3, e4⟩ := ht.pairs
  obtain ⟨-, -, -, l3, -, -, -, -⟩ := ht.lines
  have l0 := ht.lines.1
  have h3e := ht.sum_eq_three_mul_centre
  obtain ⟨n1, hT1, s1⟩ := pair_step (E := E) (by omega) (hne (by decide)) (hsq 0 0) (hsq 2 2)
  obtain ⟨n2, hT2, s2⟩ := pair_step (E := E) (by omega) (hne (by decide)) (hsq 0 1) (hsq 2 1)
  obtain ⟨n3, hT3, s3⟩ := pair_step (E := E) (by omega) (hne (by decide)) (hsq 0 2) (hsq 2 0)
  obtain ⟨n4, hT4, s4⟩ := pair_step (E := E) (by omega) (hne (by decide)) (hsq 1 0) (hsq 1 2)
  have q1 := hT1.pos
  have q2 := hT2.pos
  have q3 := hT3.pos
  have q4 := hT4.pos
  have d1 : m 0 0 ≠ m 0 1 := hne (by decide)
  have d2 : m 0 0 ≠ m 2 1 := hne (by decide)
  have d3 : m 0 1 ≠ m 0 2 := hne (by decide)
  have d4 : m 0 2 ≠ m 1 2 := hne (by decide)
  have d5 : m 1 2 ≠ m 2 2 := hne (by decide)
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;> rcases s3 with s3 | s3 <;>
    rcases s4 with s4 | s4 <;>
    first
    | omega
    | exact pick hT1 hT2 hT3 hT4 (by omega) (by omega)
        (by omega) (by omega) (by omega)
    | exact pick hT3 hT2 hT1 hT4 (by omega) (by omega)
        (by omega) (by omega) (by omega)
    | exact pick hT3 hT4 hT1 hT2 (by omega) (by omega)
        (by omega) (by omega) (by omega)
    | exact pick hT1 hT4 hT3 hT2 (by omega) (by omega)
        (by omega) (by omega) (by omega)

/-- `thm:main`. -/
theorem main (E : ℕ) :
    (∃ m, IsMagicSquareOfSquares m ∧ m 1 1 = E ^ 2) ↔
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r ≠ s ∧
        InT E s ∧ InT E r ∧ InT E (r + s) ∧ InT E (r + 2 * s) := by
  constructor
  · rintro ⟨m, hm, hc⟩
    exact exists_of_isMagicSquareOfSquares hm hc
  · rintro ⟨r, s, hr, hs, hrs, h1, h2, h3, h4⟩
    exact ⟨G E r s, G_isMagicSquareOfSquares hr hs hrs h1 h2 h3 h4, G_centre E r s⟩

/-- The open problem, restated through `thm:main`: it has a positive answer iff
for some `E` there are positive `r ≠ s` with `s, r, r + s, r + 2s ∈ T(E)`. -/
theorem formalConjectures_iff_triangles :
    FormalConjecturesStatement ↔
      ∃ E r s : ℕ, 0 < r ∧ 0 < s ∧ r ≠ s ∧
        InT E s ∧ InT E r ∧ InT E (r + s) ∧ InT E (r + 2 * s) := by
  rw [formalConjectures_iff]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨E, hE⟩ := (hm.2.1 1 1).2
    exact ⟨E, (main E).1 ⟨m, hm, by rw [hE, sq]⟩⟩
  · rintro ⟨E, h⟩
    obtain ⟨m, hm, -⟩ := (main E).2 h
    exact ⟨m, hm⟩

end MagicSquares
