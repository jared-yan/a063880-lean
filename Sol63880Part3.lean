/-
Part 3 (draft): peel-off lemmas for the classification stage of A063880.
Imports the frozen, verified `Sol63880Part2`.
-/
import Sol63880Part2

open OeisA63880

namespace Muse

open scoped ArithmeticFunction.sigma

/-- `R p` is monotone in the exponent (above `1`). -/
theorem R_mono {p : ℕ} (hp : 2 ≤ p) {e : ℕ} (he : 1 ≤ e) (k : ℕ) :
    R p e ≤ R p (e + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc R p e ≤ R p (e + k) := ih
      _ ≤ R p (e + k + 1) := (R_strictMono hp (by omega : 1 ≤ e + k)).le
      _ = R p (e + (k + 1)) := by rw [show e + (k + 1) = e + k + 1 from by omega]

/-- Splitting the master product at one prime factor. -/
theorem prod_split {n p : ℕ} (hp : p ∈ n.primeFactors) :
    ∏ q ∈ n.primeFactors, R q (n.factorization q)
      = R p (n.factorization p)
        * ∏ q ∈ n.primeFactors \ {p}, R q (n.factorization q) :=
  Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hp _

/-- The complementary product is always `≥ 1`. -/
theorem one_le_prod_sdiff {n p : ℕ} (hn : n ≠ 0) :
    1 ≤ ∏ q ∈ n.primeFactors \ {p}, R q (n.factorization q) := by
  refine Finset.prod_induction (fun q => R q (n.factorization q)) (fun x : ℚ => 1 ≤ x)
    (fun a b ha hb => ?_) le_rfl (fun q hq => ?_)
  · calc (1 : ℚ) = 1 * 1 := (one_mul 1).symm
      _ ≤ a * b := mul_le_mul ha hb zero_le_one (zero_le_one.trans ha)
  · exact R_ge_one (factorization_pos_of_mem hn (Finset.mem_sdiff.mp hq).1)

/-- Every single local factor is at most `2`. -/
theorem R_le_two {n : ℕ} (hA : A n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    R p (n.factorization p) ≤ 2 := by
  have hRp1 : 1 ≤ R p (n.factorization p) :=
    R_ge_one (factorization_pos_of_mem hA.1.ne' hp)
  have hrest := one_le_prod_sdiff hA.1.ne' (p := p)
  calc R p (n.factorization p)
      = R p (n.factorization p) * 1 := (mul_one _).symm
    _ ≤ R p (n.factorization p)
          * ∏ q ∈ n.primeFactors \ {p}, R q (n.factorization q) :=
        mul_le_mul_of_nonneg_left hrest (by linarith : (0 : ℚ) ≤ R p (n.factorization p))
    _ = ∏ q ∈ n.primeFactors, R q (n.factorization q) := (prod_split hp).symm
    _ = 2 := prod_R_eq_two hA

/-- Some local factor exceeds `1` (the product is `2`, not `1`). -/
theorem exists_R_gt_one {n : ℕ} (hA : A n) :
    ∃ p ∈ n.primeFactors, 1 < R p (n.factorization p) := by
  by_contra h
  push Not at h
  have hle : ∏ p ∈ n.primeFactors, R p (n.factorization p) ≤ 1 := by
    refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => h p hp)
    exact zero_le_one.trans (R_ge_one (factorization_pos_of_mem hA.1.ne' hp))
  rw [prod_R_eq_two hA] at hle
  norm_num at hle

/-- If `v₂(n) ≥ 3`, the product over the odd prime factors is at most `6/5`. -/
theorem odd_prod_le_of_three_le {n : ℕ} (hA : A n) (h2 : 2 ∈ n.primeFactors)
    (ha : 3 ≤ n.factorization 2) :
    ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) ≤ 6 / 5 := by
  have he2 : 1 ≤ n.factorization 2 := factorization_pos_of_mem hA.1.ne' h2
  have hR2 : (5 : ℚ) / 3 ≤ R 2 (n.factorization 2) := by
    have h := R_mono (p := 2) (by norm_num) (e := 3) (by norm_num) (n.factorization 2 - 3)
    rw [show 3 + (n.factorization 2 - 3) = n.factorization 2 from by omega] at h
    rw [R_two_three] at h
    exact h
  have hsplit := prod_split h2
  rw [prod_R_eq_two hA] at hsplit
  have hrest := one_le_prod_sdiff hA.1.ne' (p := 2)
  have hR2pos : (0 : ℚ) < R 2 (n.factorization 2) := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℚ) < 5 / 3) hR2
  have key : R 2 (n.factorization 2)
      * ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) = 2 := hsplit.symm
  have h6 : R 2 (n.factorization 2) * (6 / 5 : ℚ) ≥ 2 := by
    calc (2 : ℚ) = (5 / 3) * (6 / 5) := by norm_num
      _ ≤ R 2 (n.factorization 2) * (6 / 5) :=
        mul_le_mul_of_nonneg_right hR2 (by norm_num)
  have h7 : R 2 (n.factorization 2)
      * ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q)
      ≤ R 2 (n.factorization 2) * (6 / 5) := by rw [key]; exact h6
  exact le_of_mul_le_mul_left h7 hR2pos

/-- `R 3 4 = 121 / 82`, used for the `v₃(n) ≥ 4` case. -/
theorem R_three_four : R 3 4 = 121 / 82 := by
  norm_num [R, S, U, Finset.sum_range_succ]

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
