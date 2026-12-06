/-
Part 19: squeezes from the odd-part product bounds. When `v₂(n) ≥ 3`
the product of `R q (e_q)` over the odd prime factors is at most
`6/5`, so every single odd factor is at most `6/5`; in particular
`R 3 2 = 13/10 > 6/5` forces `v₃(n) ≤ 1`, sharpening Part 6. When
`v₂(n) = 2` the odd product is exactly `10/7`, so every odd factor is
at most `10/7`. Imports the frozen, verified `Sol63880Part18`.
-/
import Sol63880Part18

open OeisA63880

namespace Muse

/-- When `v₂(n) ≥ 3`, every odd prime factor has `R q (e_q) ≤ 6 / 5`. -/
theorem R_le_six_fifths_of_a_ge_three {n : ℕ} (hA : A n)
    (h2 : 2 ∈ n.primeFactors) (ha : 3 ≤ n.factorization 2) {q : ℕ}
    (hq : q ∈ n.primeFactors \ {2}) :
    R q (n.factorization q) ≤ 6 / 5 := by
  have hn : n ≠ 0 := hA.1.ne'
  have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hq
    (fun x => R x (n.factorization x))
  have hrest : 1 ≤ ∏ x ∈ (n.primeFactors \ {2}) \ {q}, R x (n.factorization x) :=
    one_le_prod_R hn (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)
  have hodd := odd_prod_le_of_three_le hA h2 ha
  have hRnn : (0 : ℚ) ≤ R q (n.factorization q) :=
    le_trans (by norm_num)
      (R_ge_one (factorization_pos_of_mem hn (Finset.mem_sdiff.mp hq).1))
  have hge : R q (n.factorization q) * 1
      ≤ ∏ x ∈ n.primeFactors \ {2}, R x (n.factorization x) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hrest hRnn
  linarith

/-- When `v₂(n) ≥ 3` and `3 ∣ n`, then `v₃(n) ≤ 1`. -/
theorem b_le_one_of_a_ge_three {n : ℕ} (hA : A n) (h2 : 2 ∈ n.primeFactors)
    (ha : 3 ≤ n.factorization 2) (h3 : 3 ∈ n.primeFactors) :
    n.factorization 3 ≤ 1 := by
  by_contra hb
  push Not at hb
  have h3odd : 3 ∈ n.primeFactors \ {2} :=
    Finset.mem_sdiff.mpr ⟨h3, by simp⟩
  have hle := R_le_six_fifths_of_a_ge_three hA h2 ha h3odd
  have hR : R 3 2 ≤ R 3 (n.factorization 3) := by
    have h := R_mono (p := 3) (e := 2) (by norm_num) (by norm_num)
      (n.factorization 3 - 2)
    rwa [show 2 + (n.factorization 3 - 2) = n.factorization 3 from by omega] at h
  rw [R_three_two] at hR
  linarith

/-- When `v₂(n) = 2`, every odd prime factor has `R q (e_q) ≤ 10 / 7`. -/
theorem R_le_ten_sevenths_of_a_eq_two {n : ℕ} (hA : A n)
    (ha : n.factorization 2 = 2) {q : ℕ} (hq : q ∈ n.primeFactors \ {2}) :
    R q (n.factorization q) ≤ 10 / 7 := by
  have hn : n ≠ 0 := hA.1.ne'
  have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hq
    (fun x => R x (n.factorization x))
  have hrest : 1 ≤ ∏ x ∈ (n.primeFactors \ {2}) \ {q}, R x (n.factorization x) :=
    one_le_prod_R hn (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)
  have hodd := odd_prod_eq_of_a_eq_two hA ha
  have hRnn : (0 : ℚ) ≤ R q (n.factorization q) :=
    le_trans (by norm_num)
      (R_ge_one (factorization_pos_of_mem hn (Finset.mem_sdiff.mp hq).1))
  have hge : R q (n.factorization q) * 1
      ≤ ∏ x ∈ n.primeFactors \ {2}, R x (n.factorization x) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hrest hRnn
  linarith

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
