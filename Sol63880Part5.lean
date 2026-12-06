/-
Part 5 (draft): Eq2 — the exact global 2-adic identity for A063880.
Imports the frozen, verified `Sol63880Part4`.
-/
import Sol63880Part4

open OeisA63880

namespace Muse

open scoped ArithmeticFunction.sigma

/-- `padicValNat 2` of a finset product is the sum of the values. -/
theorem padicValNat_prod {f : ℕ → ℕ} (s : Finset ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ s, f p) = ∑ p ∈ s, padicValNat 2 (f p) := by
  classical
  revert hf
  induction s using Finset.induction with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hf
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun p hp => hf p (Finset.mem_insert_of_mem hp))),
      ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]

/-- The summed 2-adic identity from `A n`. -/
theorem sum_v2_eq {n : ℕ} (hA : A n) :
    ∑ p ∈ n.primeFactors, padicValNat 2 (S p (n.factorization p))
      = 1 + ∑ p ∈ n.primeFactors, padicValNat 2 (U p (n.factorization p)) := by
  have hn : n ≠ 0 := hA.1.ne'
  have h1 : padicValNat 2 (σ 1 n) = 1 + padicValNat 2 (usigma n) := by
    rw [hA.2, padicValNat.mul two_ne_zero (usigma_pos hA.1).ne', padicValNat_self]
  rw [sigma_eq_prod hn, usigma_eq_prod n hA.1] at h1
  have hS : padicValNat 2 (∏ p ∈ n.primeFactors, S p (n.factorization p))
      = ∑ p ∈ n.primeFactors, padicValNat 2 (S p (n.factorization p)) :=
    padicValNat_prod _ (fun p _ => (S_pos p _).ne')
  have hU : padicValNat 2 (∏ p ∈ n.primeFactors, U p (n.factorization p))
      = ∑ p ∈ n.primeFactors, padicValNat 2 (U p (n.factorization p)) :=
    padicValNat_prod _ (fun p _ => (U_pos p _).ne')
  rw [show (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i)
        = ∏ p ∈ n.primeFactors, S p (n.factorization p) from rfl,
    show (∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)))
        = ∏ p ∈ n.primeFactors, U p (n.factorization p) from rfl,
    hS, hU] at h1
  exact h1

/-- Per-prime 2-adic bookkeeping for odd primes dividing `n`. -/
theorem local_key {n : ℕ} (hA : A n) {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    padicValNat 2 (S p (n.factorization p)) + (if (n.factorization p) % 2 = 0 then 1 else 0)
      = padicValNat 2 (U p (n.factorization p))
        + (if (n.factorization p) % 2 = 1 then padicValNat 2 (n.factorization p + 1) - 1
            else 0) := by
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  by_cases hev : (n.factorization p) % 2 = 0
  · rw [if_pos hev, if_neg (by omega),
      padicValNat_two_S_even_exp hprime hp2 hev, padicValNat_two_U_even_exp hprime hp2 hev]
  · have hodd : (n.factorization p) % 2 = 1 := by omega
    have hv : 1 ≤ padicValNat 2 (n.factorization p + 1) := by
      have hdvd : (2 : ℕ) ^ 1 ∣ n.factorization p + 1 := by
        rw [pow_one]
        exact ⟨(n.factorization p + 1) / 2, by omega⟩
      exact (padicValNat_dvd_iff_le (by omega)).1 hdvd
    rw [if_neg hev, if_pos hodd,
      padicValNat_two_S_odd_exp hprime hp2 hodd, padicValNat_two_U_odd_exp hprime hp2 hodd]
    omega

/-- Splitting a sum over `primeFactors` at the prime `2` (the `2`-term of `S` vanishes). -/
theorem sum_split_S {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, padicValNat 2 (S p (n.factorization p))
      = ∑ p ∈ n.primeFactors \ {2}, padicValNat 2 (S p (n.factorization p)) := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have hsub : ({2} : Finset ℕ) ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr h2
    have h := Finset.sum_sdiff hsub (f := fun p => padicValNat 2 (S p (n.factorization p)))
    rw [Finset.sum_singleton, padicValNat_two_S_two] at h
    omega
  · have hdisj : Disjoint n.primeFactors ({2} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr h2
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]

/-- Splitting a sum over `primeFactors` at the prime `2` (the `2`-term of `U` vanishes). -/
theorem sum_split_U {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, padicValNat 2 (U p (n.factorization p))
      = ∑ p ∈ n.primeFactors \ {2}, padicValNat 2 (U p (n.factorization p)) := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have hsub : ({2} : Finset ℕ) ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr h2
    have h := Finset.sum_sdiff hsub (f := fun p => padicValNat 2 (U p (n.factorization p)))
    rw [Finset.sum_singleton, padicValNat_two_U_two (factorization_pos_of_mem hn h2)] at h
    omega
  · have hdisj : Disjoint n.primeFactors ({2} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr h2
    rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]

/-- **Eq2**: the exact global 2-adic identity.
`∑_{p odd, e_p odd} (v₂(e_p + 1) - 1) = 1 + #{p odd : e_p even}`. -/
theorem eq2 {n : ℕ} (hA : A n) :
    ∑ p ∈ n.primeFactors \ {2},
        (if (n.factorization p) % 2 = 1 then padicValNat 2 (n.factorization p + 1) - 1 else 0)
      = 1 + ((n.primeFactors \ {2}).filter (fun p => (n.factorization p) % 2 = 0)).card := by
  have hn : n ≠ 0 := hA.1.ne'
  have hsum := sum_v2_eq hA
  have hkey : ∑ p ∈ n.primeFactors \ {2}, (padicValNat 2 (S p (n.factorization p))
        + (if (n.factorization p) % 2 = 0 then 1 else 0))
      = ∑ p ∈ n.primeFactors \ {2}, (padicValNat 2 (U p (n.factorization p))
        + (if (n.factorization p) % 2 = 1 then padicValNat 2 (n.factorization p + 1) - 1
            else 0)) :=
    Finset.sum_congr rfl (fun p hp => by
      have hp' := Finset.mem_sdiff.mp hp
      exact local_key hA hp'.1 (fun h => hp'.2 (Finset.mem_singleton.mpr h)))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hkey
  have hcard : ∑ p ∈ n.primeFactors \ {2}, (if (n.factorization p) % 2 = 0 then 1 else 0)
      = ((n.primeFactors \ {2}).filter (fun p => (n.factorization p) % 2 = 0)).card :=
    (Finset.card_filter _ _).symm
  rw [sum_split_S hn] at hsum
  rw [sum_split_U hn] at hsum
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
