import MagicSquares.PrimePower

/-!
# `lem:val`: `ℓ`-adic valuations of leg products, via `ℤ[i]`

Let `ℓ ≡ 1 (mod 4)` be prime with `ℓ = π π̄` in `ℤ[i]`, let `ℓᵃ ∥ E` with `a ≥ 1`, let
`p > q > 0` with `p² + q² = E²`, put `γ = p + q i`, let `πˣ ∥ γ`, and `m = min(x, 2a - x)`.
Then `ℓ^{2m} ∥ pq` if `m < a`, and `ℓ^{2a} ∣ pq` if `m = a` (`lem_val`).

Valuations are expressed by exact divisibility (`πˣ ∣ γ` and `πˣ⁺¹ ∤ γ`), as in
`ExactPow`. The steps:
* `gaussian_prime`: `π` is prime (its norm is the prime `ℓ`);
* `not_dvd_star`: `π ∤ π̄` (as `ℓ` is odd);
* in the proof of `lem_val`: `π̄^{2a-x} ∥ γ`, from `γ γ̄ = E²` and `π^{2a} ∥ E²`;
  then `ℓᵐ = πᵐ π̄ᵐ ∣ γ` but `ℓᵐ⁺¹ ∤ γ`, which gives the valuation of `pq`.
-/

namespace MagicSquares

local notation "ℤ[i]" => GaussianInt

section Gauss

variable {ℓ : ℕ} {π : ℤ[i]}

theorem norm_eq_of_mul_star (h : π * star π = (ℓ : ℤ[i])) : π.norm = ℓ := by
  have h1 := Zsqrtd.norm_eq_mul_conj π
  rw [h] at h1
  exact_mod_cast h1

theorem norm_dvd_of_dvd {α β : ℤ[i]} (h : α ∣ β) : α.norm ∣ β.norm := by
  obtain ⟨γ, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

theorem norm_mk (x y : ℤ) : (⟨x, y⟩ : ℤ[i]).norm = x * x + y * y := by
  rw [Zsqrtd.norm_def]; ring

/-- An element of prime norm is a Gaussian prime. -/
theorem gaussian_prime (hℓ : ℓ.Prime) (h : π * star π = (ℓ : ℤ[i])) : Prime π := by
  have hn := norm_eq_of_mul_star h
  apply Irreducible.prime
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff, hn] at hu
    simp only [Int.natAbs_natCast] at hu
    exact hℓ.one_lt.ne' hu
  · have h1 := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, hn] at h1
    have h2 : a.norm.natAbs * b.norm.natAbs = ℓ := by
      have := congrArg Int.natAbs h1
      rw [Int.natAbs_mul] at this
      simpa using this.symm
    rw [← h2] at hℓ
    rcases Nat.prime_mul_iff.mp hℓ with ⟨-, hb⟩ | ⟨-, ha⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)

/-- For an odd prime `ℓ = π π̄`, `π` does not divide `π̄`. -/
theorem not_dvd_star (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (h : π * star π = (ℓ : ℤ[i])) :
    ¬ π ∣ star π := by
  intro hd
  have hn := norm_eq_of_mul_star h
  have hpI : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hre : (π + star π) = ((2 * π.re : ℤ) : ℤ[i]) := by
    ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star]; ring
  have him : (π - star π) = ⟨0, 2 * π.im⟩ := by
    ext <;> simp [Zsqrtd.re_star, Zsqrtd.im_star]; ring
  have d1 : π ∣ ((2 * π.re : ℤ) : ℤ[i]) := hre ▸ dvd_add dvd_rfl hd
  have d2 : π ∣ (⟨0, 2 * π.im⟩ : ℤ[i]) := him ▸ dvd_sub dvd_rfl hd
  have n1 := norm_dvd_of_dvd d1
  have n2 := norm_dvd_of_dvd d2
  rw [hn, Zsqrtd.norm_intCast] at n1
  rw [hn, norm_mk] at n2
  -- `ℓ ∣ 2 re` and `ℓ ∣ 2 im`, hence `ℓ ∣ re`, `ℓ ∣ im`
  have hnot2 : ¬ (ℓ : ℤ) ∣ 2 := fun h => by
    have : ℓ ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) this
    have := hℓ.two_le
    omega
  have hr : (ℓ : ℤ) ∣ π.re := by
    rcases hpI.dvd_or_dvd n1 with h | h <;>
      exact (hpI.dvd_or_dvd h).resolve_left hnot2
  have hi : (ℓ : ℤ) ∣ π.im := by
    have : (ℓ : ℤ) ∣ (2 * π.im) * (2 * π.im) := by simpa using n2
    rcases hpI.dvd_or_dvd this with h | h <;>
      exact (hpI.dvd_or_dvd h).resolve_left hnot2
  -- then `ℓ² ∣ re² + im² = ℓ`
  have hsq : (ℓ : ℤ) * ℓ ∣ π.norm := by
    rw [Zsqrtd.norm_def]
    obtain ⟨r, hr⟩ := hr
    obtain ⟨s, hs⟩ := hi
    exact ⟨r * r + s * s, by rw [hr, hs]; ring⟩
  rw [hn] at hsq
  have hl : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have := Int.le_of_dvd hl hsq
  have h1 : (1 : ℤ) < ℓ := by exact_mod_cast hℓ.one_lt
  nlinarith

end Gauss

/-- `lem:val`. Here `πˣ ∥ γ` is the hypothesis `hx`, and `m = min(x, 2a - x)`.
The paper's assumptions `a ≥ 1` and `p > q > 0` are not needed: without them the
conclusion still holds (in the degenerate cases `m = a` and it is trivial). -/
theorem lem_val {ℓ a E p q x : ℕ} {π : ℤ[i]} (hℓ : ℓ.Prime) (hℓ1 : ℓ % 4 = 1)
    (hπ : π * star π = (ℓ : ℤ[i])) (hE : ExactPow ℓ a E) (h : p ^ 2 + q ^ 2 = E ^ 2)
    (hx : π ^ x ∣ (⟨p, q⟩ : ℤ[i]) ∧ ¬ π ^ (x + 1) ∣ (⟨p, q⟩ : ℤ[i])) :
    (min x (2 * a - x) < a → ExactPow ℓ (2 * min x (2 * a - x)) (p * q)) ∧
    (min x (2 * a - x) = a → ℓ ^ (2 * a) ∣ p * q) := by
  set γ : ℤ[i] := ⟨p, q⟩ with hγdef
  set m := min x (2 * a - x) with hm
  have h2 : ℓ ≠ 2 := by rintro rfl; norm_num at hℓ1
  have hP : Prime π := gaussian_prime hℓ hπ
  have hPs : Prime (star π) := by
    apply gaussian_prime hℓ
    rw [star_star, mul_comm]; exact hπ
  have hnd : ¬ π ∣ star π := not_dvd_star hℓ h2 hπ
  have hπ0 : π ≠ 0 := hP.ne_zero
  -- `E = ℓᵃ E'` with `ℓ ∤ E'`
  obtain ⟨⟨E', hE'⟩, hEx⟩ := hE
  have hE'nd : ¬ ℓ ∣ E' := fun hd => hEx (by
    rw [hE', pow_succ]; exact mul_dvd_mul_left _ hd)
  -- `π ∤ E'`
  have hπE' : ¬ π ∣ (E' : ℤ[i]) := by
    intro hd
    have := norm_dvd_of_dvd hd
    rw [norm_eq_of_mul_star hπ, Zsqrtd.norm_natCast] at this
    have : ℓ ∣ E' * E' := by exact_mod_cast this
    exact hE'nd (hℓ.dvd_mul.mp this |>.elim id id)
  -- `γ γ̄ = E²`
  have hγ : γ * star γ = (E : ℤ[i]) ^ 2 := by
    have hz : ((p : ℤ) ^ 2 + (q : ℤ) ^ 2) = (E : ℤ) ^ 2 := by exact_mod_cast h
    ext <;> simp [hγdef, sq] <;> first | linear_combination hz | ring
  -- `E² = π^{2a} · (π̄^{2a} E'²)`, and `π^{2a+1} ∤ E²`
  have hE2 : (E : ℤ[i]) ^ 2 = π ^ (2 * a) * (star π ^ (2 * a) * (E' : ℤ[i]) ^ 2) := by
    rw [hE']; push_cast
    rw [← hπ]; ring
  have hnotE : ¬ π ^ (2 * a + 1) ∣ (E : ℤ[i]) ^ 2 := by
    intro hd
    rw [hE2, pow_succ, mul_comm (π ^ (2 * a)) π, mul_comm (π ^ (2 * a)),
      mul_dvd_mul_iff_right (pow_ne_zero _ hπ0)] at hd
    rcases hP.dvd_or_dvd hd with h1 | h1
    · exact hnd (hP.dvd_of_dvd_pow h1)
    · exact hπE' (hP.dvd_of_dvd_pow h1)
  -- `πˣ ∥ γ`: write `γ = πˣ γ₀` with `π ∤ γ₀`
  obtain ⟨hxd, hxn⟩ := hx
  obtain ⟨γ₀, hγ₀⟩ := hxd
  have hγ₀n : ¬ π ∣ γ₀ := fun hd => hxn (by
    rw [hγ₀, pow_succ]; exact mul_dvd_mul_left _ hd)
  have hxle : x ≤ 2 * a := by
    by_contra hc
    apply hnotE
    rw [← hγ]
    exact ((pow_dvd_pow π (by omega)).trans ⟨γ₀, hγ₀⟩).mul_right _
  -- `π^{2a-x} ∥ γ̄`
  have hbar : π ^ (2 * a - x) ∣ star γ := by
    have h1 : π ^ x * π ^ (2 * a - x) ∣ π ^ x * (γ₀ * star γ) := by
      rw [← pow_add, show x + (2 * a - x) = 2 * a by omega, ← mul_assoc, ← hγ₀, hγ, hE2]
      exact dvd_mul_right _ _
    rw [mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at h1
    exact hP.pow_dvd_of_dvd_mul_left _ hγ₀n h1
  have hbar' : ¬ π ^ (2 * a - x + 1) ∣ star γ := by
    intro hd
    apply hnotE
    rw [← hγ, show 2 * a + 1 = x + (2 * a - x + 1) by omega, pow_add]
    exact mul_dvd_mul ⟨γ₀, hγ₀⟩ hd
  -- conjugate: `π̄^{2a-x} ∥ γ`
  have hconj : ∀ k, π ^ k ∣ star γ ↔ star π ^ k ∣ γ := fun k => by
    constructor
    · intro hd
      have := map_dvd (starRingEnd ℤ[i]) hd
      simpa [starRingEnd_apply, star_pow] using this
    · intro hd
      have := map_dvd (starRingEnd ℤ[i]) hd
      simpa [starRingEnd_apply, star_pow] using this
  have hs1 : star π ^ (2 * a - x) ∣ γ := (hconj _).mp hbar
  have hs2 : ¬ star π ^ (2 * a - x + 1) ∣ γ := fun hd => hbar' ((hconj _).mpr hd)
  -- `ℓᵐ ∣ γ`
  have hcop : IsCoprime (π ^ m) (star π ^ m) :=
    ((hP.irreducible.coprime_iff_not_dvd).mpr hnd).pow
  have hlm : ((ℓ ^ m : ℕ) : ℤ[i]) ∣ γ := by
    have h1 : π ^ m ∣ γ := (pow_dvd_pow π (min_le_left _ _)).trans ⟨γ₀, hγ₀⟩
    have h2 : star π ^ m ∣ γ := (pow_dvd_pow _ (min_le_right _ _)).trans hs1
    have := hcop.mul_dvd h1 h2
    rwa [← mul_pow, hπ, ← Nat.cast_pow] at this
  -- `ℓᵐ⁺¹ ∤ γ`
  have hlm1 : ¬ ((ℓ ^ (m + 1) : ℕ) : ℤ[i]) ∣ γ := by
    intro hd
    rw [Nat.cast_pow, ← hπ, mul_pow] at hd
    have h1 : π ^ (m + 1) ∣ γ := (dvd_mul_right _ _).trans hd
    have h2 : star π ^ (m + 1) ∣ γ := (dvd_mul_left _ _).trans hd
    have hx1 : m + 1 ≤ x := by
      by_contra hc
      exact hxn ((pow_dvd_pow π (by omega)).trans h1)
    have hx2 : m + 1 ≤ 2 * a - x := by
      by_contra hc
      exact hs2 ((pow_dvd_pow _ (by omega)).trans h2)
    omega
  -- translate to `p` and `q`
  have hcomp : ∀ n : ℕ, ((n : ℕ) : ℤ[i]) ∣ γ ↔ n ∣ p ∧ n ∣ q := fun n => by
    rw [show ((n : ℕ) : ℤ[i]) = ((n : ℤ) : ℤ[i]) by push_cast; rfl, Zsqrtd.intCast_dvd]
    simp [hγdef, Int.natCast_dvd_natCast]
  obtain ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩ := (hcomp _).mp hlm
  have hnot : ¬ (ℓ ∣ p' ∧ ℓ ∣ q') := by
    rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    apply hlm1
    rw [hcomp]
    exact ⟨⟨r, by rw [hp', hr, pow_succ]; ring⟩, ⟨s, by rw [hq', hs, pow_succ]; ring⟩⟩
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · -- `ℓ ∣ p'² + q'²`, so `ℓ` divides neither
    have hsum : ℓ ^ (2 * m) * (p' ^ 2 + q' ^ 2) = ℓ ^ (2 * m) * (ℓ ^ (2 * a - 2 * m) * E' ^ 2) := by
      calc ℓ ^ (2 * m) * (p' ^ 2 + q' ^ 2) = p ^ 2 + q ^ 2 := by rw [hp', hq']; ring
        _ = (ℓ ^ a * E') ^ 2 := by rw [h, hE']
        _ = ℓ ^ (2 * m) * (ℓ ^ (2 * a - 2 * m) * E' ^ 2) := by
          rw [← mul_assoc, ← pow_add, show 2 * m + (2 * a - 2 * m) = 2 * a by omega]; ring
    have hsum' := Nat.eq_of_mul_eq_mul_left (pow_pos hℓ.pos _) hsum
    have hdv : ℓ ∣ p' ^ 2 + q' ^ 2 := by
      rw [hsum']
      exact Dvd.dvd.mul_right (dvd_pow_self ℓ (by omega)) _
    have hp'n : ¬ ℓ ∣ p' := fun hd => hnot ⟨hd, hℓ.dvd_of_dvd_pow
      ((Nat.dvd_add_right (dvd_pow hd two_ne_zero)).mp hdv)⟩
    have hq'n : ¬ ℓ ∣ q' := fun hd => hnot ⟨hℓ.dvd_of_dvd_pow
      ((Nat.dvd_add_left (dvd_pow hd two_ne_zero)).mp hdv), hd⟩
    have hpq' : p * q = ℓ ^ (2 * m) * (p' * q') := by rw [hp', hq']; ring
    rw [hpq']
    exact exactPow_mul hℓ.pos (fun hd => (hℓ.dvd_mul.mp hd).elim hp'n hq'n)
  · rw [heq] at hp' hq'
    exact ⟨p' * q', by rw [hp', hq']; ring⟩

/-- Every prime `ℓ ≡ 1 (mod 4)` factors as `ℓ = π π̄` in `ℤ[i]`. -/
theorem exists_mul_star_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ1 : ℓ % 4 = 1) :
    ∃ π : ℤ[i], π * star π = (ℓ : ℤ[i]) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := ℓ) (by omega)
  refine ⟨⟨u, v⟩, ?_⟩
  have hz : ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) = (ℓ : ℤ) := by exact_mod_cast huv
  ext <;> simp <;> first | linear_combination hz | ring

end MagicSquares
