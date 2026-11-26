import MagicSquares.PrimePower

/-!
# The three-pair shape: last clause of `thm:primepower`

Example `ex:near`: if `r ≠ s` and three of `s, r, r + s, r + 2s` lie in `T(E)`, then
`G(E; r, s)` is an integer magic square whose centre and three complete pairs are
squares. We formalize the shape intrinsically (`IsThreePairShape`): an integer magic
square with nine distinct entries, centre `E²`, in which three of the four pairs through
the centre consist of two positive squares. `G_isThreePairShape` shows that the
squares of `ex:near` have this shape, and `no_threePairShape_prime_power` proves the
clause of `thm:primepower`: no such square has a prime-power centre root.

The proof: each complete pair gives a halved step `nⱼ ∈ T(E)` (`pair_step_int`); the
line equations force a relation `a + b = c`, `a + 2b = c` or `a + c = 2b` among the
three, whichever pair is incomplete; and `no_three` (or `T(2ᵏ) = ∅`) excludes it.
-/

namespace MagicSquares

/-- Both entries are positive squares. -/
def SqPair (P Q : ℤ) : Prop := 0 < P ∧ IsSquare P ∧ 0 < Q ∧ IsSquare Q

/-- The four pairs through the centre, `(a, i)`, `(b, h)`, `(c, g)`, `(d, f)`. -/
def centrePair (m : Fin 3 → Fin 3 → ℤ) : Fin 4 → ℤ × ℤ :=
  ![(m 0 0, m 2 2), (m 0 1, m 2 1), (m 0 2, m 2 0), (m 1 0, m 1 2)]

/-- The three-pair shape: an integer magic square with nine distinct entries and centre
`E²`, in which (at least) three of the four pairs through the centre consist of two
positive squares. -/
def IsThreePairShape (m : Fin 3 → Fin 3 → ℤ) (E : ℕ) : Prop :=
  (∃ t, IsMagic m t) ∧ m.Injective2 ∧ m 1 1 = (E : ℤ) ^ 2 ∧
    ∃ j₀ : Fin 4, ∀ j, j ≠ j₀ → SqPair (centrePair m j).1 (centrePair m j).2

/-- `pair_step` for integer entries. -/
theorem pair_step_int {E : ℕ} {P Q : ℤ} (hsum : P + Q = 2 * (E : ℤ) ^ 2) (hne : P ≠ Q)
    (h : SqPair P Q) :
    ∃ n, InT E n ∧ (P = (E : ℤ) ^ 2 + 2 * n ∨ P + 2 * n = (E : ℤ) ^ 2) := by
  obtain ⟨hP, ⟨r, hr⟩, hQ, ⟨u, hu⟩⟩ := h
  have hP' : ((P.toNat : ℕ) : ℤ) = P := Int.toNat_of_nonneg hP.le
  have hQ' : ((Q.toNat : ℕ) : ℤ) = Q := Int.toNat_of_nonneg hQ.le
  have hsqP : IsSquare P.toNat := ⟨r.natAbs, by
    have : ((P.toNat : ℕ) : ℤ) = ((r.natAbs * r.natAbs : ℕ) : ℤ) := by
      rw [hP', hr]; push_cast; rw [abs_mul_abs_self]
    exact_mod_cast this⟩
  have hsqQ : IsSquare Q.toNat := ⟨u.natAbs, by
    have : ((Q.toNat : ℕ) : ℤ) = ((u.natAbs * u.natAbs : ℕ) : ℤ) := by
      rw [hQ', hu]; push_cast; rw [abs_mul_abs_self]
    exact_mod_cast this⟩
  have hsum' : P.toNat + Q.toNat = 2 * E ^ 2 := by
    have : ((P.toNat + Q.toNat : ℕ) : ℤ) = ((2 * E ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, hP', hQ']; push_cast; exact hsum
    exact_mod_cast this
  have hne' : P.toNat ≠ Q.toNat := fun h => hne (by rw [← hP', ← hQ', h])
  obtain ⟨n, hT, hs⟩ := pair_step hsum' hne' ⟨by omega, hsqP⟩ ⟨by omega, hsqQ⟩
  refine ⟨n, hT, ?_⟩
  rcases hs with hs | hs
  · left
    have := congrArg (Nat.cast : ℕ → ℤ) hs
    rw [hP'] at this; push_cast at this; exact this
  · right
    have := congrArg (Nat.cast : ℕ → ℤ) hs
    rw [Nat.cast_add, hP'] at this; push_cast at this; exact this

/-- No three-pair shape with centre `E²` when `T(E)` has no three distinct elements in a
relation `a + b = c`, `a + 2b = c` or `a + c = 2b`. -/
theorem no_threePairShape_of {E : ℕ}
    (hno : ∀ a b c : ℕ, InT E a → InT E b → InT E c → a ≠ b → a ≠ c → b ≠ c →
      (a + b = c ∨ a + 2 * b = c ∨ a + c = 2 * b) → False)
    (m : Fin 3 → Fin 3 → ℤ) : ¬ IsThreePairShape m E := by
  rintro ⟨⟨t, ht⟩, hinj, hc, j₀, hsq⟩
  have hne : ∀ {k₁ l₁ k₂ l₂ : Fin 3}, ¬ (k₁ = k₂ ∧ l₁ = l₂) → m k₁ l₁ ≠ m k₂ l₂ :=
    fun h e => h (hinj e)
  obtain ⟨p1, p2, p3, p4⟩ := ht.pairs_int
  obtain ⟨l0, -, -, l3, -, -, -, -⟩ := ht.lines
  have h3 := ht.sum_eq_three_mul_centre_int
  have q0 : SqPair (m 0 0) (m 2 2) ∨ j₀ = 0 := by
    by_cases h : j₀ = 0; · exact Or.inr h
    exact Or.inl (hsq 0 (Ne.symm h))
  have q1 : SqPair (m 0 1) (m 2 1) ∨ j₀ = 1 := by
    by_cases h : j₀ = 1; · exact Or.inr h
    exact Or.inl (hsq 1 (Ne.symm h))
  have q2 : SqPair (m 0 2) (m 2 0) ∨ j₀ = 2 := by
    by_cases h : j₀ = 2; · exact Or.inr h
    exact Or.inl (hsq 2 (Ne.symm h))
  have q3 : SqPair (m 1 0) (m 1 2) ∨ j₀ = 3 := by
    by_cases h : j₀ = 3; · exact Or.inr h
    exact Or.inl (hsq 3 (Ne.symm h))
  clear hsq
  -- Lucas coordinates: `a = e + x`, `b = e + y`, `c = e - x - y`, `d = e - 2x - y`
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = m 0 0 - m 1 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = m 0 1 - m 1 1 := ⟨_, rfl⟩
  have ec : m 0 2 = m 1 1 - x - y := by omega
  have ed : m 1 0 = m 1 1 - 2 * x - y := by omega
  have ef : m 1 2 = m 1 1 + 2 * x + y := by omega
  have eg : m 2 0 = m 1 1 + x + y := by omega
  have eh : m 2 1 = m 1 1 - y := by omega
  have ei : m 2 2 = m 1 1 - x := by omega
  clear p1 p2 p3 p4 l0 l3 h3
  -- the four pair sums
  have r0 : m 0 0 + m 2 2 = 2 * (E : ℤ) ^ 2 := by omega
  have r1 : m 0 1 + m 2 1 = 2 * (E : ℤ) ^ 2 := by omega
  have r2 : m 0 2 + m 2 0 = 2 * (E : ℤ) ^ 2 := by omega
  have r3 : m 1 0 + m 1 2 = 2 * (E : ℤ) ^ 2 := by omega
  -- distinctness of the entries, in Lucas coordinates
  have hx0 : x ≠ 0 := fun h =>
    hne (k₁ := 0) (l₁ := 0) (k₂ := 1) (l₂ := 1) (by decide) (by omega)
  have hy0 : y ≠ 0 := fun h =>
    hne (k₁ := 0) (l₁ := 1) (k₂ := 1) (l₂ := 1) (by decide) (by omega)
  have hxy0 : x + y ≠ 0 := fun h =>
    hne (k₁ := 0) (l₁ := 2) (k₂ := 1) (l₂ := 1) (by decide) (by omega)
  have h2xy0 : 2 * x + y ≠ 0 := fun h =>
    hne (k₁ := 1) (l₁ := 0) (k₂ := 1) (l₂ := 1) (by decide) (by omega)
  have dxy : x ≠ y := fun h =>
    hne (k₁ := 0) (l₁ := 0) (k₂ := 0) (l₂ := 1) (by decide) (by omega)
  have dxy' : x ≠ -y := fun h =>
    hne (k₁ := 0) (l₁ := 0) (k₂ := 2) (l₂ := 1) (by decide) (by omega)
  have dx3 : 2 * x + y ≠ -x := fun h =>
    hne (k₁ := 1) (l₁ := 2) (k₂ := 2) (l₂ := 2) (by decide) (by omega)
  have dy2 : x ≠ -2 * y := fun h =>
    hne (k₁ := 0) (l₁ := 2) (k₂ := 0) (l₂ := 1) (by decide) (by omega)
  have d23 : 2 * x + y ≠ -(x + y) := fun h =>
    hne (k₁ := 0) (l₁ := 2) (k₂ := 1) (l₂ := 2) (by decide) (by omega)
  -- each complete pair gives a halved step in `T(E)` with a sign
  have step0 : SqPair (m 0 0) (m 2 2) →
      ∃ n, InT E n ∧ 0 < n ∧ (x = 2 * n ∨ x + 2 * n = 0) := fun hq => by
    obtain ⟨n, hT, s⟩ := pair_step_int r0 (hne (by decide)) hq
    exact ⟨n, hT, hT.pos, by omega⟩
  have step1 : SqPair (m 0 1) (m 2 1) →
      ∃ n, InT E n ∧ 0 < n ∧ (y = 2 * n ∨ y + 2 * n = 0) := fun hq => by
    obtain ⟨n, hT, s⟩ := pair_step_int r1 (hne (by decide)) hq
    exact ⟨n, hT, hT.pos, by omega⟩
  have step2 : SqPair (m 0 2) (m 2 0) →
      ∃ n, InT E n ∧ 0 < n ∧ (x + y + 2 * n = 0 ∨ x + y = 2 * n) := fun hq => by
    obtain ⟨n, hT, s⟩ := pair_step_int r2 (hne (by decide)) hq
    exact ⟨n, hT, hT.pos, by omega⟩
  have step3 : SqPair (m 1 0) (m 1 2) →
      ∃ n, InT E n ∧ 0 < n ∧ (2 * x + y + 2 * n = 0 ∨ 2 * x + y = 2 * n) := fun hq => by
    obtain ⟨n, hT, s⟩ := pair_step_int r3 (hne (by decide)) hq
    exact ⟨n, hT, hT.pos, by omega⟩
  clear hne hinj hc ec ed ef eg eh ei hx hy r0 r1 r2 r3
  fin_cases j₀
  · -- pairs `(b,h)`, `(c,g)`, `(d,f)`: `2n₃ = ±n₂ ± n₄`
    obtain ⟨n₂, hT₂, _, s₂⟩ := step1 (q1.resolve_right (by decide))
    obtain ⟨n₃, hT₃, _, s₃⟩ := step2 (q2.resolve_right (by decide))
    obtain ⟨n₄, hT₄, _, s₄⟩ := step3 (q3.resolve_right (by decide))
    have a23 : n₂ ≠ n₃ := by omega
    have a24 : n₂ ≠ n₄ := by omega
    have a34 : n₃ ≠ n₄ := by omega
    have hrel : n₂ + n₄ = 2 * n₃ ∨ n₄ + 2 * n₃ = n₂ ∨ n₂ + 2 * n₃ = n₄ := by omega
    rcases hrel with h | h | h
    · exact hno _ _ _ hT₂ hT₃ hT₄ a23 a24 a34 (Or.inr (Or.inr h))
    · exact hno _ _ _ hT₄ hT₃ hT₂ a34.symm a24.symm a23.symm (Or.inr (Or.inl h))
    · exact hno _ _ _ hT₂ hT₃ hT₄ a23 a24 a34 (Or.inr (Or.inl h))
  · -- pairs `(a,i)`, `(c,g)`, `(d,f)`: one step is the sum of the other two
    obtain ⟨n₁, hT₁, _, s₁⟩ := step0 (q0.resolve_right (by decide))
    obtain ⟨n₃, hT₃, _, s₃⟩ := step2 (q2.resolve_right (by decide))
    obtain ⟨n₄, hT₄, _, s₄⟩ := step3 (q3.resolve_right (by decide))
    have a13 : n₁ ≠ n₃ := by omega
    have a14 : n₁ ≠ n₄ := by omega
    have a34 : n₃ ≠ n₄ := by omega
    have hrel : n₁ + n₃ = n₄ ∨ n₁ + n₄ = n₃ ∨ n₃ + n₄ = n₁ := by omega
    rcases hrel with h | h | h
    · exact hno _ _ _ hT₁ hT₃ hT₄ a13 a14 a34 (Or.inl h)
    · exact hno _ _ _ hT₁ hT₄ hT₃ a14 a13 a34.symm (Or.inl h)
    · exact hno _ _ _ hT₃ hT₄ hT₁ a34 a13.symm a14.symm (Or.inl h)
  · -- pairs `(a,i)`, `(b,h)`, `(d,f)`: `n₄ = |2(±n₁) ± n₂|`
    obtain ⟨n₁, hT₁, _, s₁⟩ := step0 (q0.resolve_right (by decide))
    obtain ⟨n₂, hT₂, _, s₂⟩ := step1 (q1.resolve_right (by decide))
    obtain ⟨n₄, hT₄, _, s₄⟩ := step3 (q3.resolve_right (by decide))
    have a12 : n₁ ≠ n₂ := by omega
    have a14 : n₁ ≠ n₄ := by omega
    have a24 : n₂ ≠ n₄ := by omega
    have hrel : n₂ + 2 * n₁ = n₄ ∨ n₂ + n₄ = 2 * n₁ ∨ n₄ + 2 * n₁ = n₂ := by omega
    rcases hrel with h | h | h
    · exact hno _ _ _ hT₂ hT₁ hT₄ a12.symm a24 a14 (Or.inr (Or.inl h))
    · exact hno _ _ _ hT₂ hT₁ hT₄ a12.symm a24 a14 (Or.inr (Or.inr h))
    · exact hno _ _ _ hT₄ hT₁ hT₂ a14.symm a24.symm a12 (Or.inr (Or.inl h))
  · -- pairs `(a,i)`, `(b,h)`, `(c,g)`: one step is the sum of the other two
    obtain ⟨n₁, hT₁, _, s₁⟩ := step0 (q0.resolve_right (by decide))
    obtain ⟨n₂, hT₂, _, s₂⟩ := step1 (q1.resolve_right (by decide))
    obtain ⟨n₃, hT₃, _, s₃⟩ := step2 (q2.resolve_right (by decide))
    have a12 : n₁ ≠ n₂ := by omega
    have a13 : n₁ ≠ n₃ := by omega
    have a23 : n₂ ≠ n₃ := by omega
    have hrel : n₁ + n₂ = n₃ ∨ n₁ + n₃ = n₂ ∨ n₂ + n₃ = n₁ := by omega
    rcases hrel with h | h | h
    · exact hno _ _ _ hT₁ hT₂ hT₃ a12 a13 a23 (Or.inl h)
    · exact hno _ _ _ hT₁ hT₃ hT₂ a13 a12 a23.symm (Or.inl h)
    · exact hno _ _ _ hT₂ hT₃ hT₁ a23 a12.symm a13.symm (Or.inl h)

/-- The clause of `thm:primepower` on the three-pair shape: no integer magic square of the
three-pair shape has centre `E²` with `E` a prime power. -/
theorem no_threePairShape_prime_power {ℓ k : ℕ} (hℓ : ℓ.Prime) (m : Fin 3 → Fin 3 → ℤ) :
    ¬ IsThreePairShape m (ℓ ^ k) := by
  apply no_threePairShape_of
  intro a b c ha hb hc hab hac hbc h
  rcases eq_or_ne ℓ 2 with rfl | hodd
  · exact not_InT_two_pow k a ha
  · exact no_three hℓ hodd ha hb hc hab hac hbc h

/-! ## The squares of `ex:near` have the three-pair shape -/

/-- `G(E; r, s)` with integer entries. -/
def Gint (E r s : ℕ) : Fin 3 → Fin 3 → ℤ :=
  grid ((E : ℤ) ^ 2 + 2 * s) ((E : ℤ) ^ 2 + 2 * r) ((E : ℤ) ^ 2 - 2 * (r + s))
    ((E : ℤ) ^ 2 - 2 * (r + 2 * s)) ((E : ℤ) ^ 2) ((E : ℤ) ^ 2 + 2 * (r + 2 * s))
    ((E : ℤ) ^ 2 + 2 * (r + s)) ((E : ℤ) ^ 2 - 2 * r) ((E : ℤ) ^ 2 - 2 * s)

theorem sqPair_of_InT {E n : ℕ} (h : InT E n) :
    SqPair ((E : ℤ) ^ 2 + 2 * n) ((E : ℤ) ^ 2 - 2 * n) ∧
      SqPair ((E : ℤ) ^ 2 - 2 * n) ((E : ℤ) ^ 2 + 2 * n) := by
  obtain ⟨X, Y, hX, hXe, hYe⟩ := h.squares
  have hn := h.pos
  have e1 : (E : ℤ) ^ 2 + 2 * n = (Y : ℤ) ^ 2 := by exact_mod_cast hYe
  have e2 : (E : ℤ) ^ 2 - 2 * n = (X : ℤ) ^ 2 := by
    have : (X : ℤ) ^ 2 + 2 * n = (E : ℤ) ^ 2 := by exact_mod_cast hXe
    linarith
  have hX2 : (0 : ℤ) < (X : ℤ) ^ 2 := by positivity
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hY2 : (0 : ℤ) < (Y : ℤ) ^ 2 := by rw [← e1]; nlinarith [sq_nonneg (E : ℤ)]
  have sY : IsSquare ((E : ℤ) ^ 2 + 2 * n) := ⟨Y, by rw [e1, sq]⟩
  have sX : IsSquare ((E : ℤ) ^ 2 - 2 * n) := ⟨X, by rw [e2, sq]⟩
  exact ⟨⟨by rw [e1]; exact hY2, sY, by rw [e2]; exact hX2, sX⟩,
    ⟨by rw [e2]; exact hX2, sX, by rw [e1]; exact hY2, sY⟩⟩

/-- Example `ex:near`: if `r ≠ s` are positive and three of `s, r, r + s, r + 2s` lie in
`T(E)`, then `G(E; r, s)` has the three-pair shape. -/
theorem G_isThreePairShape {E r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (j₀ : Fin 4)
    (hT : ∀ j, j ≠ j₀ → InT E (![s, r, r + s, r + 2 * s] j)) :
    IsThreePairShape (Gint E r s) E := by
  refine ⟨⟨3 * (E : ℤ) ^ 2, ?_⟩, ?_, rfl, j₀, ?_⟩
  · constructor
    · intro i; fin_cases i <;> simp [Gint, grid, Fin.sum_univ_three] <;> ring
    · intro j; fin_cases j <;> simp [Gint, grid, Fin.sum_univ_three] <;> ring
    · simp [Gint, grid]; ring
    · simp [Gint, grid]; ring
  · intro k₁ k₂ l₁ l₂ hkl
    fin_cases k₁ <;> fin_cases k₂ <;> fin_cases l₁ <;> fin_cases l₂ <;>
      simp [Gint, grid] at hkl ⊢ <;> omega
  · intro j hj
    have h := hT j hj
    fin_cases j
    · exact (sqPair_of_InT h).1
    · exact (sqPair_of_InT h).1
    · change InT E (r + s) at h
      show SqPair ((E : ℤ) ^ 2 - 2 * ((r : ℤ) + s)) ((E : ℤ) ^ 2 + 2 * ((r : ℤ) + s))
      have h' := (sqPair_of_InT h).2
      push_cast at h'
      exact h'
    · change InT E (r + 2 * s) at h
      show SqPair ((E : ℤ) ^ 2 - 2 * ((r : ℤ) + 2 * s)) ((E : ℤ) ^ 2 + 2 * ((r : ℤ) + 2 * s))
      have h' := (sqPair_of_InT h).2
      push_cast at h'
      exact h'

end MagicSquares
