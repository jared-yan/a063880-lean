/-
# Sol63880Part31 — the ω(t) = 1 exclusion for the H3 residual

In the a = 2, b = 2 case, the powerful rest (exponent ≥ 2) cannot have
exactly one prime factor: the filtered rest equation 91·S = 100·U over
a single prime forces P ∣ 100 − 91 = 9, hence P = 3, contradicting
`rest_prime_ge_eleven` (Part 30). The t-bridge follows Part 25.
-/

import Sol63880Part30

open OeisA63880

namespace Muse

/-- The filtered rest equation with denominators cleared, over `ℕ`:
`91 * ∏ S = 100 * ∏ U` over the powerful rest. -/
theorem rest_prod_eq_filter {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    91 * ∏ p ∈ (n.primeFactors \ {2, 3}).filter
        (fun p => 2 ≤ n.factorization p), S p (n.factorization p)
      = 100 * ∏ p ∈ (n.primeFactors \ {2, 3}).filter
        (fun p => 2 ≤ n.factorization p), U p (n.factorization p) := by
  have hprod := prod_R_rest_filter hA ha h3 hb
  have hcast : (∏ p ∈ (n.primeFactors \ {2, 3}).filter
        (fun p => 2 ≤ n.factorization p), R p (n.factorization p))
      = ((∏ p ∈ (n.primeFactors \ {2, 3}).filter
          (fun p => 2 ≤ n.factorization p), S p (n.factorization p) : ℕ) : ℚ)
        / ((∏ p ∈ (n.primeFactors \ {2, 3}).filter
          (fun p => 2 ≤ n.factorization p), U p (n.factorization p) : ℕ) : ℚ) := by
    show (∏ p ∈ (n.primeFactors \ {2, 3}).filter
        (fun p => 2 ≤ n.factorization p),
        ((S p (n.factorization p) : ℚ) / (U p (n.factorization p) : ℚ))) = _
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
  rw [hcast] at hprod
  have hY : ((∏ p ∈ (n.primeFactors \ {2, 3}).filter
        (fun p => 2 ≤ n.factorization p), U p (n.factorization p) : ℕ) : ℚ)
      ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr
      (Finset.prod_pos (fun p _ => U_pos p (n.factorization p))))
  have hQ : (91 : ℚ)
      * ((∏ p ∈ (n.primeFactors \ {2, 3}).filter
          (fun p => 2 ≤ n.factorization p), S p (n.factorization p) : ℕ) : ℚ)
      = 100
        * ((∏ p ∈ (n.primeFactors \ {2, 3}).filter
          (fun p => 2 ≤ n.factorization p), U p (n.factorization p) : ℕ) : ℚ) := by
    field_simp at hprod
    linarith [hprod]
  exact_mod_cast hQ

/-- The powerful rest in the a = 2, b = 2 case does not have exactly
one prime factor. -/
theorem rest_one_card_ne_one {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ((n.primeFactors \ {2, 3}).filter
      (fun p => 2 ≤ n.factorization p)).card ≠ 1 := by
  intro hcard
  obtain ⟨P, hset⟩ := Finset.card_eq_one.mp hcard
  have hPmem : P ∈ (n.primeFactors \ {2, 3}).filter
      (fun p => 2 ≤ n.factorization p) := by
    rw [hset]; exact Finset.mem_singleton_self P
  have hP11 : 11 ≤ P := rest_prime_ge_eleven hA ha h3 hb hPmem
  have hR : ∀ q ∈ (n.primeFactors \ {2, 3}).filter
      (fun p => 2 ≤ n.factorization p),
      q.Prime ∧ 1 ≤ n.factorization q := by
    intro q hq
    have hqF : q ∈ n.primeFactors :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
    exact ⟨Nat.prime_of_mem_primeFactors hqF,
      by have := (Finset.mem_filter.mp hq).2; omega⟩
  have ht0 : 0 < ∏ q ∈ (n.primeFactors \ {2, 3}).filter
      (fun p => 2 ≤ n.factorization p), q ^ n.factorization q :=
    Finset.prod_pos (fun q hq => pow_pos (hR q hq).1.pos _)
  have htPF : (∏ q ∈ (n.primeFactors \ {2, 3}).filter
        (fun p => 2 ≤ n.factorization p), q ^ n.factorization q).primeFactors
      = (n.primeFactors \ {2, 3}).filter
        (fun p => 2 ≤ n.factorization p) :=
    primeFactors_prod_prime_pow hR
  have heq : 91 * ∏ p ∈ (∏ q ∈ (n.primeFactors \ {2, 3}).filter
          (fun p => 2 ≤ n.factorization p), q ^ n.factorization q).primeFactors,
        S p ((∏ q ∈ (n.primeFactors \ {2, 3}).filter
          (fun p => 2 ≤ n.factorization p),
            q ^ n.factorization q).factorization p)
      = 100 * ∏ p ∈ (∏ q ∈ (n.primeFactors \ {2, 3}).filter
          (fun p => 2 ≤ n.factorization p), q ^ n.factorization q).primeFactors,
        U p ((∏ q ∈ (n.primeFactors \ {2, 3}).filter
          (fun p => 2 ≤ n.factorization p),
            q ^ n.factorization q).factorization p) := by
    rw [htPF]
    have hcongr : ∀ F : ℕ → ℕ → ℕ,
        (∏ p ∈ (n.primeFactors \ {2, 3}).filter
            (fun p => 2 ≤ n.factorization p),
          F p ((∏ q ∈ (n.primeFactors \ {2, 3}).filter
              (fun p => 2 ≤ n.factorization p),
              q ^ n.factorization q).factorization p))
        = ∏ p ∈ (n.primeFactors \ {2, 3}).filter
            (fun p => 2 ≤ n.factorization p), F p (n.factorization p) := by
      intro F
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [factorization_prod_prime_pow hR p, if_pos hp]
    rw [hcongr S, hcongr U]
    exact rest_prod_eq_filter hA ha h3 hb
  have hcong := prod_S_modEq_general ht0 heq
    (show P ∈ (∏ q ∈ (n.primeFactors \ {2, 3}).filter
        (fun p => 2 ≤ n.factorization p),
          q ^ n.factorization q).primeFactors by
      rw [htPF, hset]; exact Finset.mem_singleton_self P)
  rw [htPF, hset] at hcong
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at hcong
  -- hcong : 91 % P = 100 % P
  have hP9 : P ∣ 9 := by
    have hmod : (91 : ℕ) ≡ 100 [MOD P] := hcong
    have hdvd : P ∣ 100 - 91 :=
      (Nat.modEq_iff_dvd' (by norm_num : 91 ≤ 100)).mp hmod
    have h91 : (100 : ℕ) - 91 = 9 := by norm_num
    rwa [h91] at hdvd
  have hle9 : P ≤ 9 := Nat.le_of_dvd (by norm_num) hP9
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
