/-
Part 8: Eq3 global assembly — `∑ v₃(S) = ∑ v₃(U)` over `primeFactors`.
Imports the frozen, verified `Sol63880Part7`.
-/
import Sol63880Part7

open OeisA63880

namespace Muse

open scoped ArithmeticFunction.sigma

/-- `padicValNat` of a finite product, for any prime. -/
theorem padicValNat_prod_gen {p : ℕ} [Fact p.Prime] {f : ℕ → ℕ} (s : Finset ℕ)
    (hf : ∀ q ∈ s, f q ≠ 0) :
    padicValNat p (∏ q ∈ s, f q) = ∑ q ∈ s, padicValNat p (f q) := by
  classical
  revert hf
  induction s using Finset.induction with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hf
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (Finset.mem_insert_of_mem hq))),
      ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))]

/-- **Eq3**: the summed 3-adic identity from `A n` (note `v₃(2) = 0`). -/
theorem eq3 {n : ℕ} (hA : A n) :
    ∑ p ∈ n.primeFactors, padicValNat 3 (S p (n.factorization p))
      = ∑ p ∈ n.primeFactors, padicValNat 3 (U p (n.factorization p)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hn : n ≠ 0 := hA.1.ne'
  have h1 : padicValNat 3 (σ 1 n) = padicValNat 3 (usigma n) := by
    rw [hA.2, padicValNat.mul two_ne_zero (usigma_pos hA.1).ne',
      padicValNat.eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num), zero_add]
  rw [sigma_eq_prod hn, usigma_eq_prod n hA.1] at h1
  have hS : padicValNat 3 (∏ p ∈ n.primeFactors, S p (n.factorization p))
      = ∑ p ∈ n.primeFactors, padicValNat 3 (S p (n.factorization p)) :=
    padicValNat_prod_gen _ (fun p _ => (S_pos p _).ne')
  have hU : padicValNat 3 (∏ p ∈ n.primeFactors, U p (n.factorization p))
      = ∑ p ∈ n.primeFactors, padicValNat 3 (U p (n.factorization p)) :=
    padicValNat_prod_gen _ (fun p _ => (U_pos p _).ne')
  rw [show (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i)
        = ∏ p ∈ n.primeFactors, S p (n.factorization p) from rfl,
    show (∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)))
        = ∏ p ∈ n.primeFactors, U p (n.factorization p) from rfl,
    hS, hU] at h1
  exact h1

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
