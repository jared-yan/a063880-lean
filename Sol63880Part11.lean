/-
Part 11: the mod-`7` classification of a factor with `7 ∣ U p e`:
necessarily `p % 7 = 6` with `e` odd, or `p % 7 ∈ {3, 5}` with `e ≡ 3 (mod 6)`.
Finite check via the period-`6` behaviour of powers modulo `7`.
Imports the frozen, verified `Sol63880Part10`.
-/
import Sol63880Part10

open OeisA63880

namespace Muse

/-- Powers modulo `7` have period `6` whenever `b ^ 6 ≡ 1 (mod 7)`. -/
theorem pow_mod_seven {b e : ℕ} (hb7 : (b ^ 6) % 7 = 1) :
    (b ^ e) % 7 = (b ^ (e % 6)) % 7 := by
  have hdecomp : b ^ e = (b ^ 6) ^ (e / 6) * b ^ (e % 6) := by
    rw [← pow_mul', ← pow_add, show e / 6 * 6 + e % 6 = e by omega]
  rw [hdecomp, Nat.mul_mod, Nat.pow_mod, hb7]
  simp

/-- The mod-`7` case table for `7 ∣ U p e`. -/
theorem seven_dvd_U_cases {p e : ℕ} (h : 7 ∣ U p e) :
    (p % 7 = 6 ∧ e % 2 = 1) ∨ (p % 7 = 3 ∧ e % 6 = 3) ∨ (p % 7 = 5 ∧ e % 6 = 3) := by
  obtain ⟨c, hc⟩ := h
  have hU : U p e = 1 + p ^ e := rfl
  rw [hU] at hc
  have hmod : (p ^ e) % 7 = 6 := by
    have h0 : (1 + p ^ e) % 7 = 0 := by rw [hc]; exact Nat.mul_mod_right 7 c
    have hlt : (p ^ e) % 7 < 7 := Nat.mod_lt _ (by norm_num)
    rw [Nat.add_mod] at h0
    omega
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hmod
    norm_num at hmod
  have hb : p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4
      ∨ p % 7 = 5 ∨ p % 7 = 6 := by
    have hlt := Nat.mod_lt p (show 0 < 7 by norm_num)
    omega
  rcases hb with hb|hb|hb|hb|hb|hb|hb
  · have hpe : (p ^ e) % 7 = ((p % 7) ^ e) % 7 := Nat.pow_mod p e 7
    rw [hb, Nat.zero_pow (show 0 < e by omega)] at hpe
    norm_num at hpe
    omega
  all_goals
    have hper := pow_mod_seven (b := p % 7) (e := e) (by rw [hb]; norm_num)
    have hpe : (p ^ e) % 7 = ((p % 7) ^ (e % 6)) % 7 := by
      rw [← hper]
      exact Nat.pow_mod p e 7
    have hr6 : e % 6 = 0 ∨ e % 6 = 1 ∨ e % 6 = 2 ∨ e % 6 = 3 ∨ e % 6 = 4
        ∨ e % 6 = 5 := by
      have hlt := Nat.mod_lt e (show 0 < 6 by norm_num)
      omega
    rcases hr6 with hr|hr|hr|hr|hr|hr <;> rw [hb, hr] at hpe <;>
      norm_num at hpe <;> omega

/-- Combined with the extraction: in the case `v₂(n) = 2`, `v₃(n) = 2`, some
prime `≥ 5` dividing `n` satisfies the mod-`7` case table. -/
theorem exists_seven_dvd_U_cases {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ p ∈ n.primeFactors \ {2, 3},
      (p % 7 = 6 ∧ (n.factorization p) % 2 = 1)
        ∨ (p % 7 = 3 ∧ (n.factorization p) % 6 = 3)
        ∨ (p % 7 = 5 ∧ (n.factorization p) % 6 = 3) := by
  obtain ⟨p, hp, h7⟩ := exists_seven_dvd_U hA ha h3 hb
  exact ⟨p, hp, seven_dvd_U_cases h7⟩

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
