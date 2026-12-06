/-
Part 25: the `A = 100` instantiation of Part 23's squared bound
for the `a = 2`, `b = 2` branch. The rest integer
`t = ∏ p ∈ primeFactors \ {2, 3}, p ^ n.factorization p`
has exactly the rest primes as its prime factors, with the same
exponents as in `n` (everything is tied to the single integer
`t`, as the instantiation discipline requires); clearing
denominators in `prod_R_rest` gives `91 * ∏ S = 100 * ∏ U` over
`t`, and Part 23's `sq_lt_of_general_eq` at `A = 100`, `B = 91`
(the `91` kept as the integer it is, no fraction reduced) yields
`P ^ 2 < 100 * ∏ U` over the remaining rest primes for every
rest prime `P` with exponent `≥ 2`. Imports the frozen, verified
`Sol63880Part24`.
-/
import Sol63880Part24

open OeisA63880

namespace Muse

/-- Factorization of a prime-power product over `R`: it sees
exactly the exponents of `n` on `R`, and nothing outside `R`. -/
theorem factorization_prod_prime_pow {n : ℕ} {R : Finset ℕ}
    (hR : ∀ q ∈ R, q.Prime ∧ 1 ≤ n.factorization q) (p : ℕ) :
    (∏ q ∈ R, q ^ n.factorization q).factorization p
      = if p ∈ R then n.factorization p else 0 := by
  have hterm : ∀ q ∈ R, (q ^ n.factorization q).factorization p
      = n.factorization q * (if q = p then 1 else 0) := by
    intro q hq
    rw [Nat.factorization_pow, (hR q hq).1.factorization]
    simp [Finsupp.smul_apply, Finsupp.single_apply]
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (hR q hq).1.pos.ne'),
    Finsupp.finsetSum_apply]
  by_cases hpR : p ∈ R
  · rw [if_pos hpR,
      Finset.sum_eq_single p
        (fun q hq hqp => by rw [hterm q hq, if_neg hqp, mul_zero])
        (fun hcon => absurd hpR hcon),
      hterm p hpR, if_pos rfl, mul_one]
  · rw [if_neg hpR]
    apply Finset.sum_eq_zero
    intro q hq
    rw [hterm q hq, if_neg (by rintro rfl; exact hpR hq), mul_zero]

/-- The prime-power product over `R` has exactly `R` as its set
of prime factors. -/
theorem primeFactors_prod_prime_pow {n : ℕ} {R : Finset ℕ}
    (hR : ∀ q ∈ R, q.Prime ∧ 1 ≤ n.factorization q) :
    (∏ q ∈ R, q ^ n.factorization q).primeFactors = R := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff,
    factorization_prod_prime_pow hR]
  constructor
  · intro h
    by_contra hpR
    rw [if_neg hpR] at h
    exact h rfl
  · intro hpR
    rw [if_pos hpR]
    exact Nat.one_le_iff_ne_zero.mp (hR p hpR).2

/-- The rest equation with denominators cleared, over `ℕ`:
`91 * ∏ S = 100 * ∏ U` over the rest primes. The `91` is the
integer produced by clearing `100 / 91`; it is not reduced. -/
theorem rest_prod_eq {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    91 * ∏ p ∈ n.primeFactors \ {2, 3}, S p (n.factorization p)
      = 100 * ∏ p ∈ n.primeFactors \ {2, 3}, U p (n.factorization p) := by
  have hprod := prod_R_rest hA ha h3 hb
  have hcast : (∏ p ∈ n.primeFactors \ {2, 3}, R p (n.factorization p))
      = ((∏ p ∈ n.primeFactors \ {2, 3}, S p (n.factorization p) : ℕ) : ℚ)
        / ((∏ p ∈ n.primeFactors \ {2, 3}, U p (n.factorization p) : ℕ) : ℚ) := by
    show (∏ p ∈ n.primeFactors \ {2, 3},
        ((S p (n.factorization p) : ℚ) / (U p (n.factorization p) : ℚ))) = _
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
  rw [hcast] at hprod
  have hY : ((∏ p ∈ n.primeFactors \ {2, 3}, U p (n.factorization p) : ℕ) : ℚ)
      ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr
      (Finset.prod_pos (fun p _ => U_pos p (n.factorization p))))
  have hQ : (91 : ℚ)
      * ((∏ p ∈ n.primeFactors \ {2, 3}, S p (n.factorization p) : ℕ) : ℚ)
      = 100
        * ((∏ p ∈ n.primeFactors \ {2, 3}, U p (n.factorization p) : ℕ) : ℚ) := by
    field_simp at hprod
    linarith [hprod]
  exact_mod_cast hQ

/-- The squared bound on the rest primes, in `n`-terms: every
rest prime `P` with exponent `≥ 2` satisfies
`P ^ 2 < 100 * ∏ U` over the other rest primes. -/
theorem sq_lt_rest {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) {P : ℕ}
    (hP : P ∈ n.primeFactors \ {2, 3}) (he : 2 ≤ n.factorization P) :
    P ^ 2 < 100 * ∏ q ∈ (n.primeFactors \ {2, 3}) \ {P},
      U q (n.factorization q) := by
  have hR : ∀ q ∈ n.primeFactors \ {2, 3},
      q.Prime ∧ 1 ≤ n.factorization q := by
    intro q hq
    have hqPF : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
    exact ⟨Nat.prime_of_mem_primeFactors hqPF,
      factorization_pos_of_mem hA.1.ne' hqPF⟩
  have ht0 : 0 < ∏ q ∈ n.primeFactors \ {2, 3}, q ^ n.factorization q :=
    Finset.prod_pos (fun q hq => pow_pos (hR q hq).1.pos _)
  have htPF : (∏ q ∈ n.primeFactors \ {2, 3},
      q ^ n.factorization q).primeFactors = n.primeFactors \ {2, 3} :=
    primeFactors_prod_prime_pow hR
  have heq : 91 * ∏ p ∈ (∏ q ∈ n.primeFactors \ {2, 3},
        q ^ n.factorization q).primeFactors,
        S p ((∏ q ∈ n.primeFactors \ {2, 3},
          q ^ n.factorization q).factorization p)
      = 100 * ∏ p ∈ (∏ q ∈ n.primeFactors \ {2, 3},
        q ^ n.factorization q).primeFactors,
        U p ((∏ q ∈ n.primeFactors \ {2, 3},
          q ^ n.factorization q).factorization p) := by
    rw [htPF]
    have hcongr : ∀ F : ℕ → ℕ → ℕ,
        (∏ p ∈ n.primeFactors \ {2, 3},
          F p ((∏ q ∈ n.primeFactors \ {2, 3},
            q ^ n.factorization q).factorization p))
        = ∏ p ∈ n.primeFactors \ {2, 3}, F p (n.factorization p) := by
      intro F
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [factorization_prod_prime_pow hR p, if_pos hp]
    rw [hcongr S, hcongr U]
    exact rest_prod_eq hA ha h3 hb
  have hbound := sq_lt_of_general_eq ht0 (show (0 : ℕ) < 100 by norm_num)
    heq (show P ∈ (∏ q ∈ n.primeFactors \ {2, 3},
      q ^ n.factorization q).primeFactors by rw [htPF]; exact hP)
    (show 2 ≤ (∏ q ∈ n.primeFactors \ {2, 3},
      q ^ n.factorization q).factorization P by
      rw [factorization_prod_prime_pow hR P, if_pos hP]; exact he)
  rw [htPF] at hbound
  have hcongr2 : (∏ q ∈ (n.primeFactors \ {2, 3}) \ {P},
        U q ((∏ r ∈ n.primeFactors \ {2, 3},
          r ^ n.factorization r).factorization q))
      = ∏ q ∈ (n.primeFactors \ {2, 3}) \ {P}, U q (n.factorization q) := by
    refine Finset.prod_congr rfl (fun q hq => ?_)
    have hqR : q ∈ n.primeFactors \ {2, 3} := (Finset.mem_sdiff.mp hq).1
    rw [factorization_prod_prime_pow hR q, if_pos hqR]
  rwa [hcongr2] at hbound

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
