/-
Part 27: the odd-part equation — the gateway to H1 and H2.
For `m = ∏ p ∈ primeFactors \ {2}, p ^ n.factorization p` (the
odd part of `n`, built with Part 25's factorization bridge), the
master equation splits at the prime `2` into
`(2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a + 1) * usigma m`,
where `a = n.factorization 2`. Imports the frozen, verified
`Sol63880Part26`.
-/
import Sol63880Part26

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace Muse

/-- `σ` of the odd part, as a product of local `S` factors. -/
theorem sigma_odd_part {n : ℕ} (hn : n ≠ 0) :
    σ 1 (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ {2}, S p (n.factorization p) := by
  have hR : ∀ q ∈ n.primeFactors \ {2},
      q.Prime ∧ 1 ≤ n.factorization q := by
    intro q hq
    have hqPF : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
    exact ⟨Nat.prime_of_mem_primeFactors hqPF,
      factorization_pos_of_mem hn hqPF⟩
  have hm : (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun q hq => pow_pos (hR q hq).1.pos _))
  have h1 := sigma_eq_prod hm
  rw [primeFactors_prod_prime_pow hR] at h1
  have h2 : σ 1 (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ {2},
        ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i :=
    h1.trans (Finset.prod_congr rfl (fun p hp => by
      rw [factorization_prod_prime_pow hR p, if_pos hp]))
  exact h2

/-- `usigma` of the odd part, as a product of local `U` factors. -/
theorem usigma_odd_part {n : ℕ} (hn : 0 < n) :
    usigma (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ {2}, U p (n.factorization p) := by
  have hR : ∀ q ∈ n.primeFactors \ {2},
      q.Prime ∧ 1 ≤ n.factorization q := by
    intro q hq
    have hqPF : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
    exact ⟨Nat.prime_of_mem_primeFactors hqPF,
      factorization_pos_of_mem hn.ne' hqPF⟩
  have hm : 0 < ∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p :=
    Finset.prod_pos (fun q hq => pow_pos (hR q hq).1.pos _)
  have h1 := usigma_eq_prod _ hm
  rw [primeFactors_prod_prime_pow hR] at h1
  have h2 : usigma (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ {2}, (1 + p ^ n.factorization p) :=
    h1.trans (Finset.prod_congr rfl (fun p hp => by
      rw [factorization_prod_prime_pow hR p, if_pos hp]))
  exact h2

/-- The odd-part equation: the master equation with the prime
`2` split off. -/
theorem odd_part_eq {n : ℕ} (hA : A n) (h2 : 2 ∈ n.primeFactors) :
    (2 ^ (n.factorization 2 + 1) - 1)
        * σ 1 (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p)
      = 2 * (2 ^ n.factorization 2 + 1)
        * usigma (∏ p ∈ n.primeFactors \ {2}, p ^ n.factorization p) := by
  have hσsplit : σ 1 n
      = (∑ i ∈ Finset.range (n.factorization 2 + 1), 2 ^ i)
        * ∏ p ∈ n.primeFactors \ {2},
          ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
    rw [sigma_eq_prod hA.1.ne']
    exact Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h2 _
  have husplit : usigma n
      = (1 + 2 ^ n.factorization 2)
        * ∏ p ∈ n.primeFactors \ {2}, (1 + p ^ n.factorization p) := by
    rw [usigma_eq_prod n hA.1]
    exact Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h2 _
  have hmaster0 : (∑ i ∈ Finset.range (n.factorization 2 + 1), 2 ^ i)
        * ∏ p ∈ n.primeFactors \ {2},
          ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i
      = 2 * ((1 + 2 ^ n.factorization 2)
        * ∏ p ∈ n.primeFactors \ {2}, (1 + p ^ n.factorization p)) := by
    have hA2 := hA.2
    rw [hσsplit, husplit] at hA2
    exact hA2
  have hmaster : S 2 (n.factorization 2)
        * ∏ p ∈ n.primeFactors \ {2}, S p (n.factorization p)
      = 2 * (U 2 (n.factorization 2)
        * ∏ p ∈ n.primeFactors \ {2}, U p (n.factorization p)) :=
    hmaster0
  have hC : S 2 (n.factorization 2) = 2 ^ (n.factorization 2 + 1) - 1 := by
    have h := S_mul_pred 2 (n.factorization 2) (by norm_num)
    simpa using h
  have hU : U 2 (n.factorization 2) = 2 ^ n.factorization 2 + 1 := by
    show 1 + 2 ^ n.factorization 2 = 2 ^ n.factorization 2 + 1
    rw [add_comm]
  rw [sigma_odd_part hA.1.ne', usigma_odd_part hA.1, ← hC, ← hU, mul_assoc]
  exact hmaster

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
