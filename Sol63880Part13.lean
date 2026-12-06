/-
Part 13: Eq2 and Eq3 peeled to the "rest" set `primeFactors \ {2, 3}` in the
case `v₂(n) = 2`, `v₃(n) = 2`. Eq2 becomes an exact budget identity over the
remaining primes; Eq3 becomes an exact balance of `3`-adic values there
(the local terms at `2` and `3` all vanish).
Imports the frozen, verified `Sol63880Part12`.
-/
import Sol63880Part12

open OeisA63880

namespace Muse

/-- Eq2 over the rest set: the `2`-adic weight of the odd exponents equals
`2` plus the number of even exponents, over primes `≥ 5`. -/
theorem eq2_rest {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∑ p ∈ n.primeFactors \ {2, 3},
        (if (n.factorization p) % 2 = 1 then padicValNat 2 (n.factorization p + 1) - 1 else 0)
      = 2 + ((n.primeFactors \ {2, 3}).filter
          (fun p => (n.factorization p) % 2 = 0)).card := by
  have h3mem : 3 ∈ n.primeFactors \ {2} := by
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨h3, by norm_num⟩
  have hset : (n.primeFactors \ {2}).erase 3 = n.primeFactors \ {2, 3} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
      Finset.mem_insert]
    tauto
  have hw3 : (if (n.factorization 3) % 2 = 1
      then padicValNat 2 (n.factorization 3 + 1) - 1 else 0) = 0 :=
    if_neg (by omega)
  have hc3 : (if (n.factorization 3) % 2 = 0 then 1 else 0) = 1 :=
    if_pos (by omega)
  have hsplitw := Finset.add_sum_erase (n.primeFactors \ {2})
    (fun p => if (n.factorization p) % 2 = 1
      then padicValNat 2 (n.factorization p + 1) - 1 else 0) h3mem
  rw [hset, hw3] at hsplitw
  have hcard : ((n.primeFactors \ {2}).filter
        (fun p => (n.factorization p) % 2 = 0)).card
      = 1 + ((n.primeFactors \ {2, 3}).filter
          (fun p => (n.factorization p) % 2 = 0)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    have hsplitc := Finset.add_sum_erase (n.primeFactors \ {2})
      (fun p => if (n.factorization p) % 2 = 0 then 1 else 0) h3mem
    rw [hset, hc3] at hsplitc
    omega
  have h2eq := eq2 hA
  omega

/-- Eq3 over the rest set: the `3`-adic values of `S` and `U` balance
exactly over primes `≥ 5`. -/
theorem eq3_rest {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 3 (S p (n.factorization p))
      = ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 3 (U p (n.factorization p)) := by
  have h2 : 2 ∈ n.primeFactors :=
    two_mem_of_factorization_pos hA.1.ne' (by omega)
  have hsplitS := sum_split_two_three (f := fun p => padicValNat 3 (S p (n.factorization p))) h2 h3
  have hsplitU := sum_split_two_three (f := fun p => padicValNat 3 (U p (n.factorization p))) h2 h3
  simp only [ha, hb] at hsplitS hsplitU
  have hvS2 : padicValNat 3 (S 2 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by norm_num [S, Finset.sum_range_succ])
  have hvU2 : padicValNat 3 (U 2 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by norm_num [U])
  have hvS3 : padicValNat 3 (S 3 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by norm_num [S, Finset.sum_range_succ])
  have hvU3 : padicValNat 3 (U 3 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by norm_num [U])
  rw [hvS2, hvS3] at hsplitS
  rw [hvU2, hvU3] at hsplitU
  have h3eq := eq3 hA
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
