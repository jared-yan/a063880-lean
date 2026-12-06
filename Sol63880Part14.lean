/-
Part 14: in the case `v₂(n) = 2`, `v₃(n) = 2`, the product of the local
ratios over the rest set is exactly `100 / 91`, and the local `3`-adic
difference `v₃(S q e) − v₃(U q e)` (in `ℤ`) by the class of `q` modulo `3`:
for `q ≡ 1` it is `v₃(e + 1) ≥ 0`; for `q ≡ 2` with `e` even it is `0`;
for `q ≡ 2` with `e` odd it is `v₃((e + 1) / 2) − v₃(e)`, whose sign is
governed by `e` modulo `3`.
Imports the frozen, verified `Sol63880Part13`.
-/
import Sol63880Part13

open OeisA63880

namespace Muse

/-- The product of the ratios over the rest set is `100 / 91`. -/
theorem prod_R_rest {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∏ p ∈ n.primeFactors \ {2, 3}, R p (n.factorization p) = 100 / 91 := by
  have h3mem : 3 ∈ n.primeFactors \ {2} := by
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨h3, by norm_num⟩
  have hset : (n.primeFactors \ {2}) \ {3} = n.primeFactors \ {2, 3} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h3mem
    (fun p => R p (n.factorization p))
  rw [hset, hb, R_three_two, odd_prod_eq_of_a_eq_two hA ha] at hsplit
  linarith [hsplit]

/-- For `q ≡ 1 (mod 3)`, the local `3`-adic difference is `v₃(e + 1)`. -/
theorem v3_diff_of_mod_one {q e : ℕ} (hq : q.Prime) (h1 : q % 3 = 1) :
    (padicValNat 3 (S q e) : ℤ) - (padicValNat 3 (U q e) : ℤ)
      = (padicValNat 3 (e + 1) : ℤ) := by
  rw [padicValNat_three_S_of_mod_one hq h1, padicValNat_three_U_of_mod_one h1]
  simp

/-- For `q ≡ 2 (mod 3)` with `e` even, the local `3`-adic difference is `0`. -/
theorem v3_diff_of_mod_two_even {q e : ℕ} (h2 : q % 3 = 2) (he : e % 2 = 0) :
    (padicValNat 3 (S q e) : ℤ) - (padicValNat 3 (U q e) : ℤ) = 0 := by
  rw [padicValNat_three_S_of_mod_two_even h2 he,
    padicValNat_three_U_of_mod_two_even h2 he]
  simp

/-- For `q ≡ 2 (mod 3)` with `e` odd, the local `3`-adic difference is
`v₃((e + 1) / 2) − v₃(e)` (the `v₃(q + 1)` terms cancel). -/
theorem v3_diff_of_mod_two_odd {q e : ℕ} (hq : q.Prime) (h2 : q % 3 = 2)
    (he : e % 2 = 1) :
    (padicValNat 3 (S q e) : ℤ) - (padicValNat 3 (U q e) : ℤ)
      = (padicValNat 3 ((e + 1) / 2) : ℤ) - (padicValNat 3 e : ℤ) := by
  rw [padicValNat_three_S_of_mod_two_odd hq h2 he,
    padicValNat_three_U_of_mod_two_odd h2 he]
  push_cast
  ring

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
