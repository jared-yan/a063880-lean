/-
Part 23: the squared prime bound in general form, with the local
congruences behind it. For any `x` and coefficients `A B` with
`B * ∏ S = A * ∏ U` over the prime factors of `x`, every prime
factor `P` with exponent `≥ 2` satisfies
`P ^ 2 < A * ∏ q ∈ primeFactors \ {P}, U q (x.factorization q)`.
The key local inequality is `P * (S P e - U P e) < S P e`, proved
from `S_mul_pred`. Specializations: the main equation (A = 2),
the H3 equation `7σ = 10·usigma` (A = 10) and the rest equation
`91σ = 100·usigma` (A = 100). Imports the frozen, verified
`Sol63880Part22`.
-/
import Sol63880Part22

open OeisA63880

namespace Muse

/-- `S P e ≡ 1 (mod P)` whenever `1 ≤ e`. -/
theorem S_modEq_one {P : ℕ} (hP : 2 ≤ P) {e : ℕ} (he : 1 ≤ e) :
    S P e % P = 1 := by
  induction e with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · have hS1 : S P 1 = 1 + P := by norm_num [S, Finset.sum_range_succ]
      show S P 1 % P = 1
      rw [hS1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · have hk1 : 1 ≤ k := by omega
      rw [S_succ, pow_succ, Nat.add_mul_mod_self_right]
      exact ih hk1

/-- `U P e ≡ 1 (mod P)` whenever `1 ≤ e`. -/
theorem U_modEq_one {P : ℕ} (hP : 2 ≤ P) {e : ℕ} (he : 1 ≤ e) :
    U P e % P = 1 := by
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [he']
  show (1 + P ^ (e' + 1)) % P = 1
  rw [pow_succ, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- The master congruence modulo a prime factor, for a general
`B ∏ S = A ∏ U` equation. -/
theorem prod_S_modEq_general {x A B : ℕ} (hx : 0 < x)
    (heq : B * ∏ p ∈ x.primeFactors, S p (x.factorization p)
        = A * ∏ p ∈ x.primeFactors, U p (x.factorization p))
    {P : ℕ} (hP : P ∈ x.primeFactors) :
    (B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)) % P
      = (A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)) % P := by
  have hx0 : x ≠ 0 := hx.ne'
  have hPprime : P.Prime := (Nat.mem_primeFactors.mp hP).1
  have hP2 : 2 ≤ P := hPprime.two_le
  have he : 1 ≤ x.factorization P := factorization_pos_of_mem hx0 hP
  have hSP : S P (x.factorization P) % P = 1 := S_modEq_one hP2 he
  have hUP : U P (x.factorization P) % P = 1 := U_modEq_one hP2 he
  have hsplitS := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun y => S y (x.factorization y))
  have hsplitU := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun y => U y (x.factorization y))
  have hsplitEq : B * (S P (x.factorization P)
        * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q))
      = A * (U P (x.factorization P)
        * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)) := by
    have h1 := heq
    rw [hsplitS, hsplitU] at h1
    exact h1
  have heq' : S P (x.factorization P)
        * (B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q))
      = U P (x.factorization P)
        * (A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)) := by
    rw [show S P (x.factorization P)
          * (B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q))
        = B * (S P (x.factorization P)
          * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)) by ring,
      hsplitEq]
    ring
  have hmod : (S P (x.factorization P)
        * (B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q))) % P
      = (U P (x.factorization P)
        * (A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q))) % P := by
    rw [heq']
  have hL : (S P (x.factorization P)
        * (B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q))) % P
      = (B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)) % P := by
    rw [Nat.mul_mod, hSP, one_mul, Nat.mod_mod]
  have hR : (U P (x.factorization P)
        * (A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q))) % P
      = (A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)) % P := by
    rw [Nat.mul_mod, hUP, one_mul, Nat.mod_mod]
  rw [hL, hR] at hmod
  exact hmod

/-- The squared bound: in a `B ∏ S = A ∏ U` equation, a prime factor
with exponent `≥ 2` satisfies `P ^ 2 < A * ∏_{q ≠ P} U q e_q`. -/
theorem sq_lt_of_general_eq {x A B : ℕ} (hx : 0 < x) (hA : 0 < A)
    (heq : B * ∏ p ∈ x.primeFactors, S p (x.factorization p)
        = A * ∏ p ∈ x.primeFactors, U p (x.factorization p))
    {P : ℕ} (hP : P ∈ x.primeFactors) (he : 2 ≤ x.factorization P) :
    P ^ 2 < A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hPprime : P.Prime := (Nat.mem_primeFactors.mp hP).1
  have hP2 : 2 ≤ P := hPprime.two_le
  have he1 : 1 ≤ x.factorization P := factorization_pos_of_mem hx0 hP
  have hcong := prod_S_modEq_general hx heq hP
  have hsplitS := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun y => S y (x.factorization y))
  have hsplitU := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun y => U y (x.factorization y))
  have hsplitEq : B * (S P (x.factorization P)
        * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q))
      = A * (U P (x.factorization P)
        * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)) := by
    have h1 := heq
    rw [hsplitS, hsplitU] at h1
    exact h1
  have hSposN : 0 < S P (x.factorization P) := S_pos P (x.factorization P)
  have hSposQ : (0 : ℚ) < (S P (x.factorization P) : ℚ) := by
    exact_mod_cast hSposN
  have hSneQ : (S P (x.factorization P) : ℚ) ≠ 0 := ne_of_gt hSposQ
  have hU'posN : 0 < ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) :=
    Finset.prod_pos (fun q _ => U_pos q (x.factorization q))
  have hU'posQ : (0 : ℚ)
      < ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ) := by
    exact_mod_cast hU'posN
  have hAposQ : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA
  have hPposQ : (0 : ℚ) < (P : ℚ) := by exact_mod_cast (by omega : 0 < P)
  have hs : (S P (x.factorization P) : ℚ) * ((P : ℚ) - 1)
      = (P : ℚ) ^ (x.factorization P + 1) - 1 := by
    have h1 : ((S P (x.factorization P) * (P - 1) : ℕ) : ℚ)
        = ((P ^ (x.factorization P + 1) - 1 : ℕ) : ℚ) := by
      exact_mod_cast S_mul_pred P (x.factorization P) (by omega)
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one,
      Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < P)), Nat.cast_pow,
      Nat.cast_one] at h1
  have hu : (U P (x.factorization P) : ℚ) * ((P : ℚ) - 1)
      = (P : ℚ) ^ (x.factorization P + 1) - (P : ℚ) ^ (x.factorization P)
        + (P : ℚ) - 1 := by
    have hU : (U P (x.factorization P) : ℚ)
        = 1 + (P : ℚ) ^ (x.factorization P) := by
      rw [show U P (x.factorization P) = 1 + P ^ (x.factorization P) from rfl]
      push_cast
      ring
    rw [hU]
    ring
  have hsub : ((S P (x.factorization P) : ℚ)
        - (U P (x.factorization P) : ℚ)) * ((P : ℚ) - 1)
      = (P : ℚ) ^ (x.factorization P) - (P : ℚ) := by linarith [hs, hu]
  have hkey : (P : ℚ) * ((S P (x.factorization P) : ℚ)
        - (U P (x.factorization P) : ℚ))
      < (S P (x.factorization P) : ℚ) := by
    have hP1 : (0 : ℚ) < (P : ℚ) - 1 := by
      have h2P : (2 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP2
      linarith
    have hmul : ((P : ℚ) * ((S P (x.factorization P) : ℚ)
          - (U P (x.factorization P) : ℚ))) * ((P : ℚ) - 1)
        < (S P (x.factorization P) : ℚ) * ((P : ℚ) - 1) := by
      rw [mul_assoc, hsub, hs]
      have hId : (P : ℚ) * ((P : ℚ) ^ (x.factorization P) - (P : ℚ))
          = (P : ℚ) ^ (x.factorization P + 1) - (P : ℚ) ^ 2 := by
        rw [pow_succ']
        ring
      rw [hId]
      have h2P : (2 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP2
      nlinarith [h2P]
    by_contra hcon
    push_neg at hcon
    have hle := mul_le_mul_of_nonneg_right hcon hP1.le
    linarith [hmul, hle]
  have hfac_pos : 0 < 1 - (U P (x.factorization P) : ℚ)
      / (S P (x.factorization P) : ℚ) := by
    have hUS : (U P (x.factorization P) : ℚ)
        / (S P (x.factorization P) : ℚ)
        < 1 := (div_lt_one hSposQ).mpr (by exact_mod_cast U_lt_S hPprime he)
    linarith
  have hfac_lt : 1 - (U P (x.factorization P) : ℚ)
        / (S P (x.factorization P) : ℚ)
      < 1 / (P : ℚ) := by
    have hfac : ((S P (x.factorization P) : ℚ)
          - (U P (x.factorization P) : ℚ)) / (S P (x.factorization P) : ℚ)
        = 1 - (U P (x.factorization P) : ℚ)
          / (S P (x.factorization P) : ℚ) := by
      rw [sub_div, div_self hSneQ]
    rw [← hfac, div_lt_div_iff₀ hSposQ hPposQ]
    linarith [hkey]
  have heqQ : (B : ℚ) * ((S P (x.factorization P) : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q) : ℕ) : ℚ))
      = (A : ℚ) * ((U P (x.factorization P) : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)) := by
    exact_mod_cast hsplitEq
  have hDeq : (A : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
        * (1 - (U P (x.factorization P) : ℚ)
          / (S P (x.factorization P) : ℚ))
      = (A : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
        - (B : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q) : ℕ) : ℚ) := by
    field_simp
    linear_combination heqQ
  have hDpos : 0 < (A : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
        - (B : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q) : ℕ) : ℚ) := by
    have hpos : (0 : ℚ) < (A : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
        * (1 - (U P (x.factorization P) : ℚ)
          / (S P (x.factorization P) : ℚ)) :=
      mul_pos (mul_pos hAposQ hU'posQ) hfac_pos
    rwa [hDeq] at hpos
  have hDlt : (A : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
        - (B : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q) : ℕ) : ℚ)
      < (A : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
        / (P : ℚ) := by
    have hlt : (A : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
        * (1 - (U P (x.factorization P) : ℚ)
          / (S P (x.factorization P) : ℚ))
      < (A : ℚ)
        * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
        * (1 / (P : ℚ)) :=
      mul_lt_mul_of_pos_left hfac_lt (mul_pos hAposQ hU'posQ)
    rw [mul_one_div, hDeq] at hlt
    exact hlt
  have hltN : B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)
      < A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) := by
    have h2 : ((B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)
          : ℕ) : ℚ)
        < ((A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)
          : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      linarith [hDpos]
    exact_mod_cast h2
  have hle : B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)
      ≤ A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) :=
    le_of_lt hltN
  have hDnat : P ∣ A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)
      - B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q) :=
    (Nat.modEq_iff_dvd' hle).mp hcong
  have hleP : P ≤ A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)
      - B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q) :=
    Nat.le_of_dvd (by omega) hDnat
  have hltP : (A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)
        - B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)) * P
      < A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) := by
    have hcast : ((A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)
          - B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)
          : ℕ) : ℚ)
        = (A : ℚ)
          * ((∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) : ℕ) : ℚ)
          - (B : ℚ)
          * ((∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q) : ℕ) : ℚ) := by
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]
    have h2 : (((A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)
          - B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)) * P
          : ℕ) : ℚ)
        < ((A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)
          : ℕ) : ℚ) := by
      rw [Nat.cast_mul, hcast, Nat.cast_mul]
      exact (lt_div_iff₀ hPposQ).mp hDlt
    exact_mod_cast h2
  calc P ^ 2 = P * P := by rw [pow_two]
    _ ≤ (A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q)
        - B * ∏ q ∈ x.primeFactors \ {P}, S q (x.factorization q)) * P :=
      mul_le_mul_of_nonneg_right hleP (Nat.zero_le P)
    _ < A * ∏ q ∈ x.primeFactors \ {P}, U q (x.factorization q) := hltP

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
