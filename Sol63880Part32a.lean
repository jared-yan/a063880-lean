/-
Sol63880Part32a.lean — round-3 tools, first half: the gcd of S and U,
the reduced numerator/denominator, their coprimality and positivity.

Split from Sol63880Part32.lean (2026-12-04): the single file kept being
killed by VM restarts before its ~15–35 min compile finished, so it is
now compiled in two halves, each frozen separately.

Solver of record: Muse.
-/

import Sol63880Part31

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace Muse

/-- Any common divisor of `S p e` and `U p e` divides `p + 1`:
from `d ∣ S` get `d ∣ p ^ (e + 1) - 1` (multiply by `p - 1`), and
from `d ∣ U` get `p ^ e ≡ -1`, so `p ^ (e + 1) ≡ -p ≡ 1` forces
`d ∣ p + 1`. -/
theorem dvd_add_one_of_dvd_S_U {p e d : ℕ} (hp : 2 ≤ p) (hS : d ∣ S p e)
    (hU : d ∣ U p e) : d ∣ p + 1 := by
  have h1 : d ∣ p ^ (e + 1) - 1 := by
    have h := dvd_mul_of_dvd_left hS (p - 1)
    rwa [S_mul_pred p e (by omega)] at h
  obtain ⟨k, hk⟩ : ∃ k, p ^ e + 1 = d * k := by
    refine ⟨U p e / d, ?_⟩
    have h2 : d * (U p e / d) = U p e := Nat.mul_div_cancel' hU
    have h3 : U p e = 1 + p ^ e := rfl
    omega
  have hpow : p ^ (e + 1) = p * p ^ e := by rw [pow_succ']
  have hpos : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  have hId : (p ^ (e + 1) - 1) + (p + 1) = p * (d * k) := by
    have h2 : p * (d * k) = p * (p ^ e + 1) := by rw [← hk]
    rw [h2, mul_add, mul_one, ← hpow]
    omega
  have hdvd : d ∣ p * (d * k) := ⟨p * k, by ring⟩
  have hdiff : p * (d * k) - (p ^ (e + 1) - 1) = p + 1 := by omega
  have hsub := Nat.dvd_sub hdvd h1
  rwa [hdiff] at hsub

/-- Two-step recurrence for `S`. -/
theorem S_add_two (p e : ℕ) : S p (e + 2) = S p e + p ^ (e + 1) * (p + 1) := by
  have h1 : S p (e + 2) = S p (e + 1) + p ^ (e + 2) := S_succ p (e + 1)
  have h2 : S p (e + 1) = S p e + p ^ (e + 1) := S_succ p e
  have h3 : p ^ (e + 2) = p ^ (e + 1) * p := by
    show p ^ (e + 1 + 1) = p ^ (e + 1) * p
    rw [pow_succ]
  rw [h1, h2, h3]
  ring

/-- Two-step recurrence for `U`. -/
theorem U_add_two {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    U p (e + 2) = U p e + p ^ e * (p ^ 2 - 1) := by
  have hp2 : 0 < p ^ 2 := pow_pos (by omega) 2
  have h2 : p ^ 2 = (p ^ 2 - 1) + 1 := (Nat.sub_add_cancel hp2).symm
  have hstep : p ^ e * p ^ 2 = p ^ e + p ^ e * (p ^ 2 - 1) := by
    conv_lhs => rw [h2, mul_add, mul_one]
    rw [add_comm]
  show 1 + p ^ (e + 2) = 1 + p ^ e + p ^ e * (p ^ 2 - 1)
  rw [pow_add, hstep]
  omega

/-- For odd exponents, `p + 1` divides `S p e`. -/
theorem dvd_succ_S_odd {p : ℕ} : ∀ m : ℕ, p + 1 ∣ S p (2 * m + 1) := by
  intro m
  induction m with
  | zero =>
      have h : S p 1 = 1 + p := by
        simp [S, Finset.sum_range_succ]
      rw [h]
      exact ⟨1, by ring⟩
  | succ m ih =>
      have h : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h, S_add_two]
      exact dvd_add ih (dvd_mul_left _ _)

/-- For odd exponents, `p + 1` divides `U p e`. -/
theorem dvd_succ_U_odd {p : ℕ} (hp : 1 ≤ p) : ∀ m : ℕ, p + 1 ∣ U p (2 * m + 1) := by
  intro m
  induction m with
  | zero =>
      have h : U p 1 = 1 + p := by
        show 1 + p ^ 1 = 1 + p
        rw [pow_one]
      rw [h]
      exact ⟨1, by ring⟩
  | succ m ih =>
      have h : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h, U_add_two hp]
      apply dvd_add ih
      have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        obtain ⟨w, rfl⟩ : ∃ w, p = w + 1 := ⟨p - 1, by omega⟩
        have h1 : (w + 1) ^ 2 = w ^ 2 + 2 * w + 1 := by ring
        rw [h1]
        have h2 : w ^ 2 + 2 * w + 1 - 1 = w * (w + 1 + 1) := by
          rw [Nat.add_sub_cancel]
          ring
        exact h2
      rw [hsq]
      exact dvd_mul_of_dvd_right (dvd_mul_left (p + 1) (p - 1)) _

/-- `p + 1 ∣ p ^ e - 1` for even `e`. -/
theorem dvd_succ_pow_sub_one_even {p : ℕ} (hp : 1 ≤ p) :
    ∀ m : ℕ, p + 1 ∣ p ^ (2 * m) - 1 := by
  intro m
  cases m with
  | zero => simp
  | succ m =>
      have hsq : p + 1 ∣ p ^ 2 - 1 := by
        obtain ⟨w, rfl⟩ : ∃ w, p = w + 1 := ⟨p - 1, by omega⟩
        have h1 : (w + 1) ^ 2 = w ^ 2 + 2 * w + 1 := by ring
        rw [h1]
        have h2 : w ^ 2 + 2 * w + 1 - 1 = w * (w + 1 + 1) := by
          rw [Nat.add_sub_cancel]
          ring
        rw [h2]
        exact ⟨w, by ring⟩
      have h : S (p ^ 2) m * (p ^ 2 - 1) = (p ^ 2) ^ (m + 1) - 1 :=
        S_mul_pred (p ^ 2) m (Nat.one_le_pow _ _ (by omega))
      have hpow : p ^ (2 * (m + 1)) = (p ^ 2) ^ (m + 1) := by rw [pow_mul]
      rw [hpow, ← h]
      exact dvd_mul_of_dvd_right hsq _

/-- The gcd of `S p e` and `U p e`: `1` for even `e`, `p + 1` for odd `e`. -/
theorem gcd_S_U {p e : ℕ} (hp : p.Prime) :
    Nat.gcd (S p e) (U p e) = if e % 2 = 0 then 1 else p + 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases he : e % 2 = 0
  · rw [if_pos he]
    -- gcd ∣ p + 1 and gcd ∣ U, hence gcd ∣ 2; gcd ∣ S with S odd gives gcd = 1.
    have hg1 : Nat.gcd (S p e) (U p e) ∣ p + 1 :=
      dvd_add_one_of_dvd_S_U hp2 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    obtain ⟨m, hm⟩ : ∃ m, e = 2 * m := ⟨e / 2, by omega⟩
    have hg2 : Nat.gcd (S p e) (U p e) ∣ 2 := by
      have hpe : Nat.gcd (S p e) (U p e) ∣ p ^ e - 1 :=
        dvd_trans hg1 (hm ▸ dvd_succ_pow_sub_one_even (by omega) m)
      have hU : Nat.gcd (S p e) (U p e) ∣ (p ^ e - 1) + 2 := by
        have hpos : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
        have hId : U p e = (p ^ e - 1) + 2 := by
          show 1 + p ^ e = (p ^ e - 1) + 2
          omega
        conv_rhs => rw [← hId]
        exact Nat.gcd_dvd_right _ _
      have hsub := Nat.dvd_sub hU hpe
      have hId2 : (p ^ e - 1) + 2 - (p ^ e - 1) = 2 := by
        have hpos : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
        omega
      rwa [hId2] at hsub
    rcases (Nat.dvd_prime Nat.prime_two).mp hg2 with h | h
    · exact h
    · exfalso
      have h2S : 2 ∣ S p e := h ▸ Nat.gcd_dvd_left (S p e) (U p e)
      have hodd : padicValNat 2 (S p e) = 0 := by
        by_cases hp2' : p = 2
        · rw [hp2']; exact padicValNat_two_S_two _
        · exact padicValNat_two_S_even_exp hp hp2' he
      have hSne : S p e ≠ 0 := (S_pos p e).ne'
      have := one_le_padicValNat_of_dvd hSne h2S
      omega
  · rw [if_neg he]
    obtain ⟨m, hm⟩ : ∃ m, e = 2 * m + 1 := ⟨e / 2, by omega⟩
    have hdvd1 : p + 1 ∣ Nat.gcd (S p e) (U p e) :=
      Nat.dvd_gcd (hm ▸ dvd_succ_S_odd m) (hm ▸ dvd_succ_U_odd (by omega) m)
    have hdvd2 : Nat.gcd (S p e) (U p e) ∣ p + 1 :=
      dvd_add_one_of_dvd_S_U hp2 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact le_antisymm (Nat.le_of_dvd (by omega) hdvd2)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (S_pos p e)) hdvd1)

/-- The reduced numerator of `R p e`: `S` with the gcd divided out. -/
def sred (p e : ℕ) : ℕ := S p e / Nat.gcd (S p e) (U p e)

/-- The reduced denominator of `R p e`: `U` with the gcd divided out. -/
def ured (p e : ℕ) : ℕ := U p e / Nat.gcd (S p e) (U p e)

theorem coprime_sred_ured (p e : ℕ) : Nat.Coprime (sred p e) (ured p e) :=
  Nat.coprime_div_gcd_div_gcd
    (show 0 < Nat.gcd (S p e) (U p e) from
      Nat.gcd_pos_of_pos_left _ (S_pos p e))

theorem sred_pos (p e : ℕ) : 0 < sred p e :=
  Nat.div_pos (Nat.le_of_dvd (S_pos p e) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (S_pos p e))

theorem ured_pos (p e : ℕ) : 0 < ured p e :=
  Nat.div_pos
    (Nat.le_of_dvd (show 0 < 1 + p ^ e by omega) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_left _ (S_pos p e))

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
