import MagicSquares.Triangles

/-!
# The remark after `thm:main`: the condition `r ≠ s` can be dropped

If `r = s`, the four conditions say `s, 2s, 3s ∈ T(E)`, and then (`lem:ap`) the numbers
`E² + 2ks` are squares for `-3 ≤ k ≤ 3`. Four of them already form four distinct
squares in arithmetic progression, which Fermat's theorem forbids.

Fermat's theorem on four squares in arithmetic progression is not in Mathlib (Mathlib
has `not_fermat_42`, `a⁴ + b⁴ ≠ c²`, which does not imply it), so it enters here as the
hypothesis `FermatFourSquaresAP`. The reduction uses only `s, 2s ∈ T(E)`: the squares
`E² - 4s`, `E² - 2s`, `E²`, `E² + 2s` are in arithmetic progression with difference `2s`.
-/

namespace MagicSquares

/-- Fermat's theorem: there are no four distinct squares in arithmetic progression. -/
def FermatFourSquaresAP : Prop :=
  ∀ a b c d r : ℤ, r ≠ 0 → b ^ 2 = a ^ 2 + r → c ^ 2 = a ^ 2 + 2 * r → d ^ 2 = a ^ 2 + 3 * r →
    False

/-- If `s` and `2s` both lie in `T(E)`, then `E² - 4s`, `E² - 2s`, `E²`, `E² + 2s` are four
distinct squares in arithmetic progression. -/
theorem fourSquaresAP_of_InT {E s : ℕ} (h1 : InT E s) (h2 : InT E (2 * s)) :
    ∃ a b c d r : ℤ, r ≠ 0 ∧ b ^ 2 = a ^ 2 + r ∧ c ^ 2 = a ^ 2 + 2 * r ∧
      d ^ 2 = a ^ 2 + 3 * r := by
  obtain ⟨X₁, Y₁, -, hX₁, hY₁⟩ := h1.squares
  obtain ⟨X₂, -, -, hX₂, -⟩ := h2.squares
  have hs := h1.pos
  refine ⟨X₂, X₁, E, Y₁, 2 * s, by positivity, ?_, ?_, ?_⟩
  · have a1 : ((X₁ : ℤ)) ^ 2 + 2 * s = (E : ℤ) ^ 2 := by exact_mod_cast hX₁
    have a2 : ((X₂ : ℤ)) ^ 2 + 2 * (2 * s : ℕ) = (E : ℤ) ^ 2 := by exact_mod_cast hX₂
    push_cast at a2
    linarith
  · have a2 : ((X₂ : ℤ)) ^ 2 + 2 * (2 * s : ℕ) = (E : ℤ) ^ 2 := by exact_mod_cast hX₂
    push_cast at a2
    linarith
  · have b1 : (E : ℤ) ^ 2 + 2 * s = ((Y₁ : ℤ)) ^ 2 := by exact_mod_cast hY₁
    have a2 : ((X₂ : ℤ)) ^ 2 + 2 * (2 * s : ℕ) = (E : ℤ) ^ 2 := by exact_mod_cast hX₂
    push_cast at a2
    linarith

/-- The remark after `thm:main`, assuming Fermat's theorem: in `thm:main` the condition
`r ≠ s` can be dropped. -/
theorem main_without_ne (hF : FermatFourSquaresAP) (E : ℕ) :
    (∃ m, IsMagicSquareOfSquares m ∧ m 1 1 = E ^ 2) ↔
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
        InT E s ∧ InT E r ∧ InT E (r + s) ∧ InT E (r + 2 * s) := by
  rw [main]
  constructor
  · rintro ⟨r, s, hr, hs, -, h⟩
    exact ⟨r, s, hr, hs, h⟩
  · rintro ⟨r, s, hr, hs, h1, h2, h3, h4⟩
    by_cases hrs : r = s
    · subst hrs
      exfalso
      obtain ⟨a, b, c, d, t, ht, hb, hc, hd⟩ :=
        fourSquaresAP_of_InT (E := E) (s := r) h1 (by rwa [two_mul])
      exact hF a b c d t ht hb hc hd
    · exact ⟨r, s, hr, hs, hrs, h1, h2, h3, h4⟩

end MagicSquares
