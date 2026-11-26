import MagicSquares.CountRoots

/-!
# Primitive representations and square roots of `-1`

`primReps n` is the finite set of `(a, b)` with `a > b > 0`, `gcd(a, b) = 1` and
`a² + b² = n`. For odd `n > 2`,
```
numRoots n = 2 * #(primReps n)        (numRoots_eq_two_mul)
```
via `((a, b), ±) ↦ ±a/b (mod n)`. Injectivity is the `(ad - bc)(ad + bc)` argument of
`primitive_rep_unique`, now modulo `n`; surjectivity is Thue's pigeonhole argument
(`thue`).
-/

namespace MagicSquares

/-- Primitive representations `n = a² + b²` with `a > b > 0`. -/
def primReps (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun x => x.2 < x.1 ∧ 0 < x.2 ∧ Nat.Coprime x.1 x.2 ∧ x.1 ^ 2 + x.2 ^ 2 = n)

theorem mem_primReps {n a b : ℕ} :
    (a, b) ∈ primReps n ↔ b < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a ^ 2 + b ^ 2 = n := by
  simp only [primReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, h1, h2, h3, h4⟩ <;> nlinarith

/-! ## Two representations that agree modulo `n` -/

section TwoReps

variable {n a b c d : ℕ} (h1 : a ^ 2 + b ^ 2 = n) (h2 : c ^ 2 + d ^ 2 = n)
  (hb : 0 < b) (hd : 0 < d) (hba : b < a) (hdc : d < c)
include h1 h2 hb hd hba hdc

theorem rep_eq_of_dvd_sub (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (h : (n : ℤ) ∣ (a : ℤ) * d - b * c) : a = c ∧ b = d := by
  have H1 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = n := by exact_mod_cast h1
  have H2 : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = n := by exact_mod_cast h2
  have ha0 : (0 : ℤ) < a := by exact_mod_cast (show 0 < a by omega)
  have hc0 : (0 : ℤ) < c := by exact_mod_cast (show 0 < c by omega)
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hd0 : (0 : ℤ) < d := by exact_mod_cast hd
  have hn : (0 : ℤ) < n := by rw [← H1]; positivity
  have hsum : ((a : ℤ) * d - b * c) ^ 2 + ((a : ℤ) * c + b * d) ^ 2 = (n : ℤ) ^ 2 := by
    linear_combination ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) * H1 + (n : ℤ) * H2
  have hpos : 0 < (a : ℤ) * c + b * d := by
    have := mul_pos ha0 hc0
    have := mul_pos hb0 hd0
    linarith
  have hlt : |(a : ℤ) * d - b * c| < n := by
    have := pow_pos hpos 2
    exact abs_lt_of_sq_lt_sq (by linarith) hn.le
  have hX0 := Int.eq_zero_of_abs_lt_dvd h hlt
  have had : a * d = b * c := by
    have : (a : ℤ) * d = b * c := by linarith
    exact_mod_cast this
  have hac : a ∣ c := hab.dvd_of_dvd_mul_right ⟨d, by rw [mul_comm c b, ← had]⟩
  have hca : c ∣ a := hcd.dvd_of_dvd_mul_right ⟨b, by rw [had, mul_comm]⟩
  obtain rfl : a = c := Nat.dvd_antisymm hac hca
  refine ⟨rfl, ?_⟩
  have : a * d = a * b := by rw [had, mul_comm]
  exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm

theorem not_dvd_add_of_reps : ¬ (n : ℤ) ∣ (a : ℤ) * d + b * c := by
  rintro ⟨k, hk⟩
  have H1 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = n := by exact_mod_cast h1
  have H2 : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = n := by exact_mod_cast h2
  have ha0 : (0 : ℤ) < a := by exact_mod_cast (show 0 < a by omega)
  have hc0 : (0 : ℤ) < c := by exact_mod_cast (show 0 < c by omega)
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hd0 : (0 : ℤ) < d := by exact_mod_cast hd
  have hba' : (b : ℤ) < a := by exact_mod_cast hba
  have hdc' : (d : ℤ) < c := by exact_mod_cast hdc
  have hn : (0 : ℤ) < n := by rw [← H1]; positivity
  have hsum : ((a : ℤ) * d + b * c) ^ 2 + ((a : ℤ) * c - b * d) ^ 2 = (n : ℤ) ^ 2 := by
    linear_combination ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) * H1 + (n : ℤ) * H2
  have hYpos : 0 < (a : ℤ) * d + b * c := by
    have := mul_pos ha0 hd0
    have := mul_pos hb0 hc0
    linarith
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k ≤ 0 := by omega
    have := mul_nonpos_of_nonneg_of_nonpos hn.le hk0'
    linarith
  have hYL : (n : ℤ) ≤ (a : ℤ) * d + b * c := by
    have := mul_le_mul_of_nonneg_left hk1 hn.le
    rw [hk]
    linarith
  have hY2 := pow_le_pow_left₀ hn.le hYL 2
  have hz : ((a : ℤ) * c - b * d) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hz' : (a : ℤ) * c - b * d = 0 := pow_eq_zero_iff two_ne_zero |>.mp hz
  have : (b : ℤ) * d < a * c := mul_lt_mul'' hba' hdc' hb0.le hd0.le
  linarith

end TwoReps

theorem coprime_snd_of_rep {a b : ℕ} (hab : Nat.Coprime a b) : Nat.Coprime b (a ^ 2 + b ^ 2) := by
  apply Nat.coprime_of_dvd
  intro k hk hkb hkn
  have h2 : k ∣ a ^ 2 := (Nat.dvd_add_left (dvd_pow hkb two_ne_zero)).mp hkn
  have hka := hk.dvd_of_dvd_pow h2
  have := Nat.dvd_gcd hka hkb
  rw [hab.gcd_eq_one] at this
  exact hk.one_lt.ne' (Nat.dvd_one.mp this)

/-! ## The two-to-one map to square roots of `-1` -/

/-- `+1` or `-1`. -/
def sgn {n : ℕ} (e : Bool) : ZMod n := if e then 1 else -1

theorem sgn_sq {n : ℕ} (e : Bool) : (sgn e : ZMod n) ^ 2 = 1 := by
  cases e <;> simp [sgn]

theorem sgn_not {n : ℕ} (e : Bool) : (sgn (!e) : ZMod n) = - sgn e := by
  cases e <;> simp [sgn]

/-- `((a, b), e) ↦ ±a/b (mod n)`. -/
noncomputable def phi (n : ℕ) (x : (ℕ × ℕ) × Bool) : ZMod n :=
  sgn x.2 * (x.1.1 : ZMod n) * ((x.1.2 : ZMod n))⁻¹

theorem zmod_dvd_of_eq {n : ℕ} {x y : ℤ} (h : (x : ZMod n) = y) : (n : ℤ) ∣ x - y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, sub_self]

/-- Thue's lemma, in the form needed: every square root of `-1` modulo an odd `n > 2`
comes from a primitive representation. -/
theorem thue {n : ℕ} (hn : 2 < n) (hodd : ¬ 2 ∣ n) {t : ZMod n} (ht : t ^ 2 = -1) :
    ∃ a b : ℕ, ∃ e : Bool, (a, b) ∈ primReps n ∧
      (a : ZMod n) = sgn e * t * (b : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt n := ⟨_, rfl⟩
  have hs1 : n < (s + 1) ^ 2 := hs ▸ Nat.lt_succ_sqrt' n
  have hs2 : s ^ 2 ≤ n := hs ▸ Nat.sqrt_le' n
  -- pigeonhole on `[0, s]²`
  obtain ⟨⟨x1, y1⟩, h1, ⟨x2, y2⟩, h2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (s + 1) ×ˢ Finset.range (s + 1))
      (t := (Finset.univ : Finset (ZMod n)))
      (f := fun x => (x.1 : ZMod n) - t * (x.2 : ZMod n))
      (by rw [Finset.card_product, Finset.card_range, Finset.card_univ, ZMod.card]; nlinarith)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  simp only [Finset.mem_product, Finset.mem_range] at h1 h2
  simp only at heq
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (x1 : ℤ) - x2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = (y1 : ℤ) - y2 := ⟨_, rfl⟩
  have hXY : (X : ZMod n) = t * (Y : ZMod n) := by
    rw [hX, hY]; push_cast; linear_combination heq
  have hXb : X ^ 2 ≤ (s : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
  have hYb : Y ^ 2 ≤ (s : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
  have hs2' : (s : ℤ) ^ 2 ≤ n := by exact_mod_cast hs2
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnz : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    apply hne
    simp only [Prod.mk.injEq]
    omega
  -- `n ∣ X² + Y²`
  have hdvd : (n : ℤ) ∣ X ^ 2 + Y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hXY]
    linear_combination (Y : ZMod n) ^ 2 * ht
  -- a lift of `t` to `ℤ`
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (t.val : ℤ) := ⟨_, rfl⟩
  have hTt : (T : ZMod n) = t := by rw [hT]; simp
  have hT2 : (n : ℤ) ∣ T ^ 2 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hTt, ht, neg_add_cancel]
  have hXT : (n : ℤ) ∣ X - T * Y := zmod_dvd_of_eq (by push_cast; rw [hTt, hXY])
  -- `n ∣ Y` is impossible
  have hY_not : ¬ ((n : ℤ) ∣ Y) := by
    intro h
    rcases hnz with hX0 | hY0
    · have hXd : (n : ℤ) ∣ X := by
        have := dvd_add hXT (Dvd.dvd.mul_left h T)
        rwa [sub_add_cancel] at this
      have hX2 : (n : ℤ) ^ 2 ≤ X ^ 2 :=
        Int.le_of_dvd (lt_of_le_of_ne (sq_nonneg X) (Ne.symm (pow_ne_zero 2 hX0)))
          (pow_dvd_pow_of_dvd hXd 2)
      nlinarith
    · have hY2 : (n : ℤ) ^ 2 ≤ Y ^ 2 :=
        Int.le_of_dvd (lt_of_le_of_ne (sq_nonneg Y) (Ne.symm (pow_ne_zero 2 hY0)))
          (pow_dvd_pow_of_dvd h 2)
      nlinarith
  -- `X² + Y² = n`
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < X ^ 2 + Y ^ 2 := by
    rcases hnz with h | h
    · have := lt_of_le_of_ne (sq_nonneg X) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg Y]
    · have := lt_of_le_of_ne (sq_nonneg Y) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg X]
  have hk1 : 0 < k := by
    by_contra hk0
    have := mul_nonpos_of_nonneg_of_nonpos hn0.le (not_lt.mp hk0)
    linarith
  have hk2 : k ≤ 2 := by nlinarith
  have hsum : X ^ 2 + Y ^ 2 = n := by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · linarith
    · -- `X² = Y² = n`, so `X = ±Y`, and then `n ∣ 2Y`, so `n ∣ Y`
      exfalso
      have hX2 : X ^ 2 = n := by linarith
      have hY2 : Y ^ 2 = n := by linarith
      have h2Y : (n : ℤ) ∣ 2 * Y := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hX2.trans hY2.symm) with h | h
        · have h' := hXT
          rw [h] at h'
          have := dvd_sub (Dvd.dvd.mul_left h' (1 + T)) (Dvd.dvd.mul_right hT2 (-Y))
          rwa [show (1 + T) * (Y - T * Y) - (T ^ 2 + 1) * (-Y) = 2 * Y by ring] at this
        · have h' := hXT
          rw [h] at h'
          have := dvd_add (Dvd.dvd.mul_left h' (T - 1)) (Dvd.dvd.mul_right hT2 Y)
          rwa [show (T - 1) * (-Y - T * Y) + (T ^ 2 + 1) * Y = 2 * Y by ring] at this
      have hc : Nat.Coprime n 2 :=
        Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd)
      have hco : IsCoprime (n : ℤ) 2 := by exact_mod_cast Nat.isCoprime_iff_coprime.mpr hc
      exact hY_not (hco.dvd_of_dvd_mul_left h2Y)
  -- primitivity
  have hprim : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ∣ X ∧ (q : ℤ) ∣ Y) := by
    rintro q hq ⟨⟨X', rfl⟩, ⟨Y', rfl⟩⟩
    have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.one_lt
    obtain ⟨n', hn'⟩ : ∃ n' : ℤ, n' = X' ^ 2 + Y' ^ 2 := ⟨_, rfl⟩
    have hnn : (n : ℤ) = q ^ 2 * n' := by rw [← hsum, hn']; ring
    have hn'pos : 0 < n' := by
      by_contra h
      have : (n : ℤ) ≤ 0 := by rw [hnn]; nlinarith [sq_nonneg (q : ℤ)]
      linarith
    have hA : (q : ℤ) * n' ∣ X' - T * Y' := by
      have h := hXT
      rw [hnn, show (q : ℤ) * X' - T * ((q : ℤ) * Y') = q * (X' - T * Y') by ring,
        show (q : ℤ) ^ 2 * n' = q * (q * n') by ring] at h
      exact (mul_dvd_mul_iff_left (by positivity)).mp h
    have hB : (q : ℤ) * n' ∣ T ^ 2 + 1 := by
      have : (q : ℤ) * n' ∣ n := ⟨q, by rw [hnn]; ring⟩
      exact this.trans hT2
    have hC : (q : ℤ) * n' ∣ n' := by
      have := dvd_add (Dvd.dvd.mul_right hA (X' + T * Y')) (Dvd.dvd.mul_right hB (Y' ^ 2))
      rwa [show (X' - T * Y') * (X' + T * Y') + (T ^ 2 + 1) * Y' ^ 2 = n' by rw [hn']; ring]
        at this
    have := Int.le_of_dvd hn'pos hC
    nlinarith
  -- pass to natural numbers `|X|`, `|Y|`
  have ha2 : ((X.natAbs : ℕ) : ℤ) ^ 2 = X ^ 2 := Int.natAbs_sq X
  have hb2 : ((Y.natAbs : ℕ) : ℤ) ^ 2 = Y ^ 2 := Int.natAbs_sq Y
  have hab2 : X.natAbs ^ 2 + Y.natAbs ^ 2 = n := by
    have : ((X.natAbs : ℕ) : ℤ) ^ 2 + ((Y.natAbs : ℕ) : ℤ) ^ 2 = n := by rw [ha2, hb2, hsum]
    exact_mod_cast this
  have hcop : Nat.Coprime X.natAbs Y.natAbs := by
    apply Nat.coprime_of_dvd
    intro q hq hqa hqb
    exact hprim q hq ⟨Int.ofNat_dvd_left.mpr hqa, Int.ofNat_dvd_left.mpr hqb⟩
  have hb0 : 0 < Y.natAbs := by
    rcases Nat.eq_zero_or_pos Y.natAbs with h | h
    · exfalso
      apply hY_not
      rw [Int.natAbs_eq_zero.mp h]
      exact dvd_zero _
    · exact h
  have ha0 : 0 < X.natAbs := by
    rcases Nat.eq_zero_or_pos X.natAbs with h | h
    · exfalso
      have hX0 : X = 0 := Int.natAbs_eq_zero.mp h
      apply hY_not
      have h1 : (n : ℤ) ∣ T * Y := by
        have := hXT; rw [hX0, zero_sub] at this; exact (dvd_neg).mp this
      have h2 := dvd_sub (Dvd.dvd.mul_left h1 T) (Dvd.dvd.mul_right hT2 Y)
      rw [show T * (T * Y) - (T ^ 2 + 1) * Y = -Y by ring] at h2
      exact (dvd_neg).mp h2
    · exact h
  have hab_ne : X.natAbs ≠ Y.natAbs := by
    intro hab
    apply hodd
    exact ⟨X.natAbs ^ 2, by rw [← hab2, ← hab]; ring⟩
  -- the root relation `|X| ≡ ± t |Y|`
  have hrel : ∃ e : Bool,
      ((X.natAbs : ℕ) : ZMod n) = sgn e * t * ((Y.natAbs : ℕ) : ZMod n) := by
    have hXz := hXY
    rcases Int.natAbs_eq X with hXa | hXa <;> rcases Int.natAbs_eq Y with hYb | hYb <;>
      rw [hXa, hYb] at hXz <;> simp only [Int.cast_neg, Int.cast_natCast] at hXz
    · exact ⟨true, by simp only [sgn, ↓reduceIte, one_mul]; exact hXz⟩
    · exact ⟨false, by simp only [sgn, Bool.false_eq_true, ↓reduceIte]; linear_combination hXz⟩
    · exact ⟨false, by simp only [sgn, Bool.false_eq_true, ↓reduceIte]; linear_combination -hXz⟩
    · exact ⟨true, by simp only [sgn, ↓reduceIte, one_mul]; linear_combination -hXz⟩
  obtain ⟨e, he⟩ := hrel
  rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hgt
  · refine ⟨Y.natAbs, X.natAbs, !e,
      mem_primReps.mpr ⟨hlt, ha0, hcop.symm, by rw [add_comm]; exact hab2⟩, ?_⟩
    rw [sgn_not]
    linear_combination (sgn e * t) * he + (((Y.natAbs : ℕ) : ZMod n) * sgn e ^ 2) * ht
      - ((Y.natAbs : ℕ) : ZMod n) * sgn_sq (n := n) e
  · exact ⟨X.natAbs, Y.natAbs, e, mem_primReps.mpr ⟨hgt, hb0, hcop, hab2⟩, he⟩

/-- For odd `n > 2`, `-1` has exactly twice as many square roots modulo `n` as `n` has
primitive representations `a² + b²` with `a > b > 0`. -/
theorem numRoots_eq_two_mul {n : ℕ} (hn : 2 < n) (hodd : ¬ 2 ∣ n) :
    numRoots n = 2 * (primReps n).card := by
  have : NeZero n := ⟨by omega⟩
  unfold numRoots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [show 2 * (primReps n).card = (primReps n ×ˢ (Finset.univ : Finset Bool)).card by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]]
  symm
  have hinv : ∀ {a b : ℕ}, (a, b) ∈ primReps n → (b : ZMod n) * (b : ZMod n)⁻¹ = 1 := by
    intro a b h
    obtain ⟨-, -, hco, hsum⟩ := mem_primReps.mp h
    exact ZMod.coe_mul_inv_eq_one b (hsum ▸ coprime_snd_of_rep hco)
  have hzero : ∀ {a b : ℕ}, (a, b) ∈ primReps n →
      (a : ZMod n) ^ 2 + (b : ZMod n) ^ 2 = 0 := by
    intro a b h
    obtain ⟨-, -, -, hsum⟩ := mem_primReps.mp h
    have : ((a ^ 2 + b ^ 2 : ℕ) : ZMod n) = 0 := by rw [hsum, ZMod.natCast_self]
    exact_mod_cast this
  apply Finset.card_bij (fun x _ => phi n x)
  · rintro ⟨⟨a, b⟩, e⟩ hx
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, phi]
    linear_combination ((a : ZMod n) ^ 2 * ((b : ZMod n))⁻¹ ^ 2) * sgn_sq (n := n) e
      + ((b : ZMod n))⁻¹ ^ 2 * hzero hx - ((b : ZMod n) * ((b : ZMod n))⁻¹ + 1) * hinv hx
  · rintro ⟨⟨a, b⟩, e⟩ hx ⟨⟨c, d⟩, e'⟩ hy hphi
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hx hy
    simp only [phi] at hphi
    have key : (sgn e : ZMod n) * (a : ZMod n) * (d : ZMod n) =
        (sgn e' : ZMod n) * (c : ZMod n) * (b : ZMod n) := by
      linear_combination ((b : ZMod n) * (d : ZMod n)) * hphi
        - ((sgn e : ZMod n) * (a : ZMod n) * (d : ZMod n)) * hinv hx
        + ((sgn e' : ZMod n) * (c : ZMod n) * (b : ZMod n)) * hinv hy
    obtain ⟨hba, hb, hab, h1⟩ := mem_primReps.mp hx
    obtain ⟨hdc, hd, hcd, h2⟩ := mem_primReps.mp hy
    have hdiff : ¬ ((a : ZMod n) * (d : ZMod n) = -((c : ZMod n) * (b : ZMod n))) := by
      intro h
      apply not_dvd_add_of_reps h1 h2 hb hd hba hdc
      have := zmod_dvd_of_eq (n := n) (x := (a : ℤ) * d + b * c) (y := 0)
        (by push_cast; linear_combination h)
      rwa [sub_zero] at this
    have hsame : (a : ZMod n) * (d : ZMod n) = (c : ZMod n) * (b : ZMod n) → a = c ∧ b = d :=
      fun h => rep_eq_of_dvd_sub h1 h2 hb hd hba hdc hab hcd
        (zmod_dvd_of_eq (x := (a : ℤ) * d) (y := (b : ℤ) * c)
          (by push_cast; linear_combination h))
    cases e <;> cases e' <;>
      simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, neg_inj] at key
    · obtain ⟨rfl, rfl⟩ := hsame key; rfl
    · exact (hdiff (by linear_combination -key)).elim
    · exact (hdiff (by linear_combination key)).elim
    · obtain ⟨rfl, rfl⟩ := hsame key; rfl
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨a, b, e, hmem, he⟩ := thue hn hodd ht
    refine ⟨((a, b), e), by simp [hmem], ?_⟩
    simp only [phi]
    rw [he]
    linear_combination (t * (b : ZMod n) * ((b : ZMod n))⁻¹) * sgn_sq (n := n) e
      + t * hinv hmem

end MagicSquares
