/-
Part 21: exact odd products for the remaining classification
branches. In general the odd part of the master product is
`2 / R 2 a`; it equals `2` when `a ∈ {0, 1}` and `6/5`, `34/31`,
`22/21` when `a = 3, 4, 5`. Imports the frozen, verified
`Sol63880Part20`.
-/
import Sol63880Part20

open OeisA63880

namespace Muse

/-- `R 2 4 = 31 / 17`. -/
theorem R_two_four : R 2 4 = 31 / 17 := by
  norm_num [R, S, U, Finset.sum_range_succ]

/-- `R 2 5 = 21 / 11`. -/
theorem R_two_five : R 2 5 = 21 / 11 := by
  norm_num [R, S, U, Finset.sum_range_succ]

/-- The odd part of the master product is `2 / R 2 a`. -/
theorem odd_prod_eq {n : ℕ} (hA : A n) (h2 : 2 ∈ n.primeFactors) :
    ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q)
      = 2 / R 2 (n.factorization 2) := by
  have hn : n ≠ 0 := hA.1.ne'
  have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h2
    (fun x => R x (n.factorization x))
  rw [prod_R_eq_two hA] at hsplit
  have hRpos : (0 : ℚ) < R 2 (n.factorization 2) :=
    lt_of_lt_of_le (by norm_num) (R_ge_one (factorization_pos_of_mem hn h2))
  rw [eq_div_iff (ne_of_gt hRpos), mul_comm]
  exact hsplit.symm

/-- When `a = 1` the odd product is exactly `2`. -/
theorem odd_prod_eq_two_of_a_eq_one {n : ℕ} (hA : A n)
    (h2 : 2 ∈ n.primeFactors) (ha : n.factorization 2 = 1) :
    ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) = 2 := by
  have hR21 : R 2 1 = 1 :=
    (R_eq_one_iff Nat.prime_two (by norm_num)).mpr rfl
  rw [odd_prod_eq hA h2, ha, hR21, div_one]

/-- When `2 ∤ n` the odd product is the whole product, exactly `2`. -/
theorem odd_prod_eq_two_of_two_not_mem {n : ℕ} (hA : A n)
    (h2 : 2 ∉ n.primeFactors) :
    ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) = 2 := by
  have hset : n.primeFactors \ {2} = n.primeFactors :=
    Finset.sdiff_eq_self_iff_disjoint.mpr
      (Finset.disjoint_singleton_right.mpr h2)
  rw [hset]
  exact prod_R_eq_two hA

/-- When `a = 3` the odd product is exactly `6 / 5`. -/
theorem odd_prod_eq_of_a_eq_three {n : ℕ} (hA : A n)
    (h2 : 2 ∈ n.primeFactors) (ha : n.factorization 2 = 3) :
    ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) = 6 / 5 := by
  rw [odd_prod_eq hA h2, ha, R_two_three]
  norm_num

/-- When `a = 4` the odd product is exactly `34 / 31`. -/
theorem odd_prod_eq_of_a_eq_four {n : ℕ} (hA : A n)
    (h2 : 2 ∈ n.primeFactors) (ha : n.factorization 2 = 4) :
    ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) = 34 / 31 := by
  rw [odd_prod_eq hA h2, ha, R_two_four]
  norm_num

/-- When `a = 5` the odd product is exactly `22 / 21`. -/
theorem odd_prod_eq_of_a_eq_five {n : ℕ} (hA : A n)
    (h2 : 2 ∈ n.primeFactors) (ha : n.factorization 2 = 5) :
    ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) = 22 / 21 := by
  rw [odd_prod_eq hA h2, ha, R_two_five]
  norm_num

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
