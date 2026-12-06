/-
Part 9 (first piece): the generic `Eq_ℓ` identity and its peeled forms at
`ℓ = 7` and `ℓ = 13` for the case `v₂(n) = 2`, `v₃(n) = 2` — the exactness
hooks the remaining classification needs (the residual product there is
`100/91`, and `7, 13` are the primes of `91`).
Imports the frozen, verified `Sol63880Part8`.
-/
import Sol63880Part8

open OeisA63880

namespace Muse

open scoped ArithmeticFunction.sigma

/-- **Eq_ℓ**: for every prime `ℓ`, the summed `ℓ`-adic identity from `A n`. -/
theorem eq_ell {n : ℕ} (hA : A n) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∑ p ∈ n.primeFactors, padicValNat ℓ (S p (n.factorization p))
      = padicValNat ℓ 2
        + ∑ p ∈ n.primeFactors, padicValNat ℓ (U p (n.factorization p)) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hn : n ≠ 0 := hA.1.ne'
  have h1 : padicValNat ℓ (σ 1 n) = padicValNat ℓ 2 + padicValNat ℓ (usigma n) := by
    rw [hA.2, padicValNat.mul two_ne_zero (usigma_pos hA.1).ne']
  rw [sigma_eq_prod hn, usigma_eq_prod n hA.1] at h1
  have hS : padicValNat ℓ (∏ p ∈ n.primeFactors, S p (n.factorization p))
      = ∑ p ∈ n.primeFactors, padicValNat ℓ (S p (n.factorization p)) :=
    padicValNat_prod_gen _ (fun p _ => (S_pos p _).ne')
  have hU : padicValNat ℓ (∏ p ∈ n.primeFactors, U p (n.factorization p))
      = ∑ p ∈ n.primeFactors, padicValNat ℓ (U p (n.factorization p)) :=
    padicValNat_prod_gen _ (fun p _ => (U_pos p _).ne')
  rw [show (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i)
        = ∏ p ∈ n.primeFactors, S p (n.factorization p) from rfl,
    show (∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)))
        = ∏ p ∈ n.primeFactors, U p (n.factorization p) from rfl,
    hS, hU] at h1
  exact h1

/-- Split a sum over `primeFactors` into the `2`-term, the `3`-term and the rest. -/
theorem sum_split_two_three {n : ℕ} {f : ℕ → ℕ} (h2 : 2 ∈ n.primeFactors)
    (h3 : 3 ∈ n.primeFactors) :
    ∑ p ∈ n.primeFactors, f p
      = f 2 + f 3 + ∑ p ∈ n.primeFactors \ {2, 3}, f p := by
  have h3' : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, h3⟩
  have hset : n.primeFactors \ {2, 3} = (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    tauto
  rw [hset, ← Finset.add_sum_erase _ _ h2, ← Finset.add_sum_erase _ _ h3',
    ← add_assoc]

theorem v7_S_two_two : padicValNat 7 (S 2 2) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h : S 2 2 = 7 := by norm_num [S, Finset.sum_range_succ]
  rw [h]
  exact padicValNat_self

theorem v7_S_three_two : padicValNat 7 (S 3 2) = 0 := by
  have h : S 3 2 = 13 := by norm_num [S, Finset.sum_range_succ]
  rw [h]
  exact padicValNat.eq_zero_of_not_dvd (by norm_num)

theorem v7_U_two_two : padicValNat 7 (U 2 2) = 0 := by
  have h : U 2 2 = 5 := by norm_num [U]
  rw [h]
  exact padicValNat.eq_zero_of_not_dvd (by norm_num)

theorem v7_U_three_two : padicValNat 7 (U 3 2) = 0 := by
  have h : U 3 2 = 10 := by norm_num [U]
  rw [h]
  exact padicValNat.eq_zero_of_not_dvd (by norm_num)

theorem v13_S_two_two : padicValNat 13 (S 2 2) = 0 := by
  have h : S 2 2 = 7 := by norm_num [S, Finset.sum_range_succ]
  rw [h]
  exact padicValNat.eq_zero_of_not_dvd (by norm_num)

theorem v13_S_three_two : padicValNat 13 (S 3 2) = 1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h : S 3 2 = 13 := by norm_num [S, Finset.sum_range_succ]
  rw [h]
  exact padicValNat_self

theorem v13_U_two_two : padicValNat 13 (U 2 2) = 0 := by
  have h : U 2 2 = 5 := by norm_num [U]
  rw [h]
  exact padicValNat.eq_zero_of_not_dvd (by norm_num)

theorem v13_U_three_two : padicValNat 13 (U 3 2) = 0 := by
  have h : U 3 2 = 10 := by norm_num [U]
  rw [h]
  exact padicValNat.eq_zero_of_not_dvd (by norm_num)

/-- Peeled `Eq₇` for `v₂(n) = 2`, `v₃(n) = 2`: over the primes `≥ 5`, the
`U`-side carries exactly one more factor of `7` than the `S`-side. -/
theorem eq7_rest {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 7 (U p (n.factorization p))
      = 1 + ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 7 (S p (n.factorization p)) := by
  have h2 : 2 ∈ n.primeFactors :=
    two_mem_of_factorization_pos hA.1.ne' (by omega)
  have h := eq_ell hA (ℓ := 7) (by norm_num)
  rw [sum_split_two_three h2 h3, sum_split_two_three h2 h3] at h
  rw [ha, hb, v7_S_two_two, v7_S_three_two, v7_U_two_two, v7_U_three_two,
    padicValNat.eq_zero_of_not_dvd (show ¬ (7 ∣ 2) by norm_num)] at h
  omega

/-- Peeled `Eq₁₃` for `v₂(n) = 2`, `v₃(n) = 2`: same shape as `Eq₇`. -/
theorem eq13_rest {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 13 (U p (n.factorization p))
      = 1 + ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 13 (S p (n.factorization p)) := by
  have h2 : 2 ∈ n.primeFactors :=
    two_mem_of_factorization_pos hA.1.ne' (by omega)
  have h := eq_ell hA (ℓ := 13) (by norm_num)
  rw [sum_split_two_three h2 h3, sum_split_two_three h2 h3] at h
  rw [ha, hb, v13_S_two_two, v13_S_three_two, v13_U_two_two, v13_U_three_two,
    padicValNat.eq_zero_of_not_dvd (show ¬ (13 ∣ 2) by norm_num)] at h
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
