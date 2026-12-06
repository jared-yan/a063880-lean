/-
Part 26: the exact Eq5 balance for the `a ≡ 3 (mod 4)` branch
(the hardest Eq5 hook, per the verified external-review ledger).
For `a % 4 = 3`, the prime `2` itself pays `1 + v₅((a+1)/4)` on
the `S` side and nothing on the `U` side, so the odd primes must
repay exactly that amount — an equality, not a bound:
`∑_{p odd} v₅(S p e_p) + (1 + v₅((a+1)/4)) = ∑_{p odd} v₅(U p e_p)`.
Imports the frozen, verified `Sol63880Part25`.
-/
import Sol63880Part25

open OeisA63880

namespace Muse

/-- Local value at `2`: for `a % 4 = 3`,
`v₅(S 2 a) = 1 + v₅((a + 1) / 4)` (LTE at `5` via `16 ^ m - 1`,
`m = (a + 1) / 4`). -/
theorem padicValNat_five_S_two_of_mod_four_eq_three {a : ℕ}
    (ha : a % 4 = 3) :
    padicValNat 5 (S 2 a) = 1 + padicValNat 5 ((a + 1) / 4) := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hm : a + 1 = 4 * ((a + 1) / 4) := by omega
  have hm0 : (a + 1) / 4 ≠ 0 := by omega
  have hS0 : S 2 a = 2 ^ (a + 1) - 1 := by
    have h := S_mul_pred 2 a (by norm_num)
    simpa using h
  have h2 : (2 : ℕ) ^ (a + 1) = 16 ^ ((a + 1) / 4) := by
    conv_lhs => rw [hm, pow_mul]
    norm_num
  have hS : S 2 a = 16 ^ ((a + 1) / 4) - 1 := by rw [hS0, h2]
  have h := padicValNat.pow_sub_pow (p := 5) (x := 16) (y := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm0
  rw [one_pow, show (16 : ℕ) - 1 = 15 by norm_num] at h
  have h15 : padicValNat 5 15 = 1 := by
    rw [show (15 : ℕ) = 5 * 3 by norm_num,
      padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
  rw [h15] at h
  rw [hS]
  exact h

/-- Local value at `2`: for `a % 4 = 3`, `v₅(U 2 a) = 0`
(`2 ^ a ≡ 3 (mod 5)`, so `U 2 a ≡ 4 (mod 5)`). -/
theorem padicValNat_five_U_two_of_mod_four_eq_three {a : ℕ}
    (ha : a % 4 = 3) : padicValNat 5 (U 2 a) = 0 := by
  have h2a : (2 ^ a) % 5 = 3 := by
    have h := pow_mod_five (b := 2) (e := a) (by norm_num)
    rw [ha] at h
    have h3 : (2 ^ 3 : ℕ) % 5 = 3 := by norm_num
    rw [h3] at h
    exact h
  apply padicValNat.eq_zero_of_not_dvd
  intro hdvd
  have hU : U 2 a = 1 + 2 ^ a := rfl
  rw [hU] at hdvd
  omega

/-- The exact Eq5 balance for `a ≡ 3 (mod 4)`: the odd primes'
net `U`-side payment equals `1 + v₅((a + 1) / 4)` exactly. -/
theorem eq5_balance_a_mod_four_eq_three {n : ℕ} (hA : A n)
    (h2 : 2 ∈ n.primeFactors) (ha4 : n.factorization 2 % 4 = 3) :
    ∑ p ∈ n.primeFactors \ {2}, padicValNat 5 (S p (n.factorization p))
      + (1 + padicValNat 5 ((n.factorization 2 + 1) / 4))
    = ∑ p ∈ n.primeFactors \ {2}, padicValNat 5 (U p (n.factorization p)) := by
  have h := eq_ell hA Nat.prime_five
  have h52 : padicValNat 5 2 = 0 :=
    padicValNat.eq_zero_of_not_dvd (by norm_num)
  rw [h52] at h
  have hsplitS : ∑ p ∈ n.primeFactors, padicValNat 5 (S p (n.factorization p))
      = padicValNat 5 (S 2 (n.factorization 2))
        + ∑ p ∈ n.primeFactors \ {2},
          padicValNat 5 (S p (n.factorization p)) := by
    rw [Finset.sdiff_singleton_eq_erase]
    exact (Finset.add_sum_erase _ _ h2).symm
  have hsplitU : ∑ p ∈ n.primeFactors, padicValNat 5 (U p (n.factorization p))
      = padicValNat 5 (U 2 (n.factorization 2))
        + ∑ p ∈ n.primeFactors \ {2},
          padicValNat 5 (U p (n.factorization p)) := by
    rw [Finset.sdiff_singleton_eq_erase]
    exact (Finset.add_sum_erase _ _ h2).symm
  rw [hsplitS, hsplitU, padicValNat_five_S_two_of_mod_four_eq_three ha4,
    padicValNat_five_U_two_of_mod_four_eq_three ha4] at h
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
