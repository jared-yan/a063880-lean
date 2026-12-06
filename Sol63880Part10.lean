/-
Part 10: extraction from the peeled `Eq₇` / `Eq₁₃` identities — in the case
`v₂(n) = 2`, `v₃(n) = 2` there are primes `≥ 5` dividing `n` whose `U`-factor
is divisible by `7`, resp. by `13`; and `7 ∣ U p e` forces `e` odd (since
`-1` is not a square modulo `7`).
Imports the frozen, verified `Sol63880Part9`.
-/
import Sol63880Part9

open OeisA63880

namespace Muse

/-- If the summed `ℓ`-adic valuation of the `U`-factors is positive, some
single factor is divisible by `ℓ`. -/
theorem exists_dvd_U_of_sum_pos {s : Finset ℕ} {ℓ : ℕ} {e : ℕ → ℕ}
    (h : 1 ≤ ∑ p ∈ s, padicValNat ℓ (U p (e p))) :
    ∃ p ∈ s, ℓ ∣ U p (e p) := by
  by_contra hcon
  push_neg at hcon
  have h0 : ∑ p ∈ s, padicValNat ℓ (U p (e p)) = 0 :=
    Finset.sum_eq_zero (fun p hp => padicValNat.eq_zero_of_not_dvd (hcon p hp))
  omega

/-- In the case `v₂(n) = 2`, `v₃(n) = 2`, some prime `≥ 5` dividing `n` has
`7 ∣ U p (n.factorization p)`. -/
theorem exists_seven_dvd_U {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ p ∈ n.primeFactors \ {2, 3}, 7 ∣ U p (n.factorization p) := by
  apply exists_dvd_U_of_sum_pos
  show 1 ≤ ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 7 (U p (n.factorization p))
  have h := eq7_rest hA ha h3 hb
  omega

/-- In the case `v₂(n) = 2`, `v₃(n) = 2`, some prime `≥ 5` dividing `n` has
`13 ∣ U p (n.factorization p)`. -/
theorem exists_thirteen_dvd_U {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ p ∈ n.primeFactors \ {2, 3}, 13 ∣ U p (n.factorization p) := by
  apply exists_dvd_U_of_sum_pos
  show 1 ≤ ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 13 (U p (n.factorization p))
  have h := eq13_rest hA ha h3 hb
  omega

/-- `7 ∣ U p e` forces `e` odd: otherwise `p ^ e` would be a square modulo
`7`, but `p ^ e ≡ -1 ≡ 6 (mod 7)` and `6` is not a square mod `7`. -/
theorem seven_dvd_U_imp_odd {p e : ℕ} (h : 7 ∣ U p e) : e % 2 = 1 := by
  obtain ⟨c, hc⟩ := h
  have hU : U p e = 1 + p ^ e := rfl
  rw [hU] at hc
  have hmod : (p ^ e) % 7 = 6 := by
    have h0 : (1 + p ^ e) % 7 = 0 := by rw [hc]; exact Nat.mul_mod_right 7 c
    have hlt : (p ^ e) % 7 < 7 := Nat.mod_lt _ (by norm_num)
    rw [Nat.add_mod] at h0
    omega
  by_contra hne
  have hev : e % 2 = 0 := by omega
  obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
  have hsq : (p ^ e) % 7 = ((p ^ k % 7) ^ 2) % 7 := by
    rw [hk, pow_mul', Nat.pow_mod]
  rw [hsq] at hmod
  have hr : p ^ k % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have hr7 : p ^ k % 7 = 0 ∨ p ^ k % 7 = 1 ∨ p ^ k % 7 = 2 ∨ p ^ k % 7 = 3
      ∨ p ^ k % 7 = 4 ∨ p ^ k % 7 = 5 ∨ p ^ k % 7 = 6 := by omega
  rcases hr7 with h|h|h|h|h|h|h <;> rw [h] at hmod <;> norm_num at hmod

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
