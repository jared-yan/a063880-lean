/-
Part 6 (draft): classification, first kills.
Imports the frozen, verified `Sol63880Part5`.
-/
import Sol63880Part5

open OeisA63880

namespace Muse

open scoped ArithmeticFunction.sigma

/-- Any sub-product of the ratio factors over `primeFactors` is `≥ 1`. -/
theorem one_le_prod_R {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    1 ≤ ∏ q ∈ s, R q (n.factorization q) := by
  refine Finset.prod_induction (fun q => R q (n.factorization q)) (fun x : ℚ => 1 ≤ x)
    (fun a b ha hb => ?_) le_rfl (fun q hq => ?_)
  · calc (1 : ℚ) = 1 * 1 := (one_mul 1).symm
      _ ≤ a * b := mul_le_mul ha hb zero_le_one (zero_le_one.trans ha)
  · exact R_ge_one (factorization_pos_of_mem hn (hs hq))

/-- Membership of `2` from a positive factorization value at `2`. -/
theorem two_mem_of_factorization_pos {n : ℕ} (hn : n ≠ 0)
    (h : 0 < n.factorization 2) : 2 ∈ n.primeFactors := by
  rw [Nat.mem_primeFactors]
  refine ⟨Nat.prime_two, ?_, hn⟩
  by_contra hdvd
  exact h.ne' ((Nat.factorization_eq_zero_iff n 2).mpr (Or.inr (Or.inl hdvd)))

/-- If `v₂(n) = 2`, the odd part of the ratio product is exactly `10/7`. -/
theorem odd_prod_eq_of_a_eq_two {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2) :
    ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) = 10 / 7 := by
  have hn : n ≠ 0 := hA.1.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    two_mem_of_factorization_pos hn (by omega)
  have hsplit := prod_split h2mem
  have hmaster := prod_R_eq_two hA
  rw [ha, R_two_two] at hsplit
  linarith

/-- If `v₂(n) = 2` and `3 ∣ n`, then `v₃(n) ≤ 3`. -/
theorem b_le_three_of_a_eq_two {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) : n.factorization 3 ≤ 3 := by
  have hn : n ≠ 0 := hA.1.ne'
  by_contra hb
  push Not at hb
  have h3odd : 3 ∈ n.primeFactors \ {2} :=
    Finset.mem_sdiff.mpr ⟨h3, by simp⟩
  have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h3odd
    (fun q => R q (n.factorization q))
  have hodd := odd_prod_eq_of_a_eq_two hA ha
  have hrest : 1 ≤ ∏ q ∈ (n.primeFactors \ {2}) \ {3}, R q (n.factorization q) :=
    one_le_prod_R hn (fun q hq => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1)
  have hR : R 3 4 ≤ R 3 (n.factorization 3) := by
    have h := R_mono (p := 3) (e := 4) (by norm_num) (by norm_num) (n.factorization 3 - 4)
    rwa [show 4 + (n.factorization 3 - 4) = n.factorization 3 from by omega] at h
  rw [R_three_four] at hR
  have hge : (121 : ℚ) / 82 * 1 ≤ ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) := by
    rw [hsplit]
    exact mul_le_mul hR hrest (by norm_num) (by linarith [hR])
  rw [hodd] at hge
  norm_num at hge

/-- If `v₂(n) ≥ 3` and `3 ∣ n`, then `v₃(n) ≤ 2`. -/
theorem b_le_two_of_a_ge_three {n : ℕ} (hA : A n) (h2 : 2 ∈ n.primeFactors)
    (ha : 3 ≤ n.factorization 2) (h3 : 3 ∈ n.primeFactors) : n.factorization 3 ≤ 2 := by
  have hn : n ≠ 0 := hA.1.ne'
  by_contra hb
  push Not at hb
  have h3odd : 3 ∈ n.primeFactors \ {2} :=
    Finset.mem_sdiff.mpr ⟨h3, by simp⟩
  have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h3odd
    (fun q => R q (n.factorization q))
  have hodd := odd_prod_le_of_three_le hA h2 ha
  have hrest : 1 ≤ ∏ q ∈ (n.primeFactors \ {2}) \ {3}, R q (n.factorization q) :=
    one_le_prod_R hn (fun q hq => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1)
  have hR : R 3 3 ≤ R 3 (n.factorization 3) := by
    have h := R_mono (p := 3) (e := 3) (by norm_num) (by norm_num) (n.factorization 3 - 3)
    rwa [show 3 + (n.factorization 3 - 3) = n.factorization 3 from by omega] at h
  rw [R_three_three] at hR
  have hge : (10 : ℚ) / 7 * 1 ≤ ∏ q ∈ n.primeFactors \ {2}, R q (n.factorization q) := by
    rw [hsplit]
    exact mul_le_mul hR hrest (by norm_num) (by linarith [hR])
  linarith

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
