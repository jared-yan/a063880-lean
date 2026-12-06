/-
Part 22: the largest-prime congruence. For any prime factor `P` of
`n`, reducing the master identity `∏ S = 2 ∏ U` modulo `P` (where
`S P e ≡ U P e ≡ 1 (mod P)`) gives `∏_{q ≠ P} S ≡ 2 ∏_{q ≠ P} U
(mod P)`. When moreover `e_P ≥ 2`, the rest ratio lies strictly
between `1` and `2`, so `0 < 2·Urest − Srest < Urest` is a positive
multiple of `P`: hence `P < ∏_{q ≠ P} U q (e_q)`. In particular the
largest prime factor with exponent `≥ 2` is bounded by the unitary
part of the rest. Imports the frozen, verified `Sol63880Part21`.
-/
import Sol63880Part21

open OeisA63880

namespace Muse

/-- Reducing the master identity modulo a prime factor `P`. -/
theorem prod_S_modEq {n : ℕ} (hA : A n) {P : ℕ} (hP : P ∈ n.primeFactors) :
    (∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q)) % P
      = (2 * ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q)) % P := by
  have hn0 : n ≠ 0 := hA.1.ne'
  have hPprime : P.Prime := (Nat.mem_primeFactors.mp hP).1
  have hP2 : 2 ≤ P := hPprime.two_le
  have he : 1 ≤ n.factorization P := factorization_pos_of_mem hn0 hP
  have hSP : S P (n.factorization P) % P = 1 := by
    have hgen : ∀ e : ℕ, 1 ≤ e → S P e % P = 1 := by
      intro e h1e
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
    exact hgen _ he
  have hUP : U P (n.factorization P) % P = 1 := by
    obtain ⟨e', he'⟩ : ∃ e', n.factorization P = e' + 1 :=
      ⟨n.factorization P - 1, by omega⟩
    rw [he']
    show (1 + P ^ (e' + 1)) % P = 1
    rw [pow_succ, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hsig : ∏ q ∈ n.primeFactors, S q (n.factorization q)
      = 2 * ∏ q ∈ n.primeFactors, U q (n.factorization q) := by
    have h1 := hA.2
    rw [sigma_eq_prod hn0, usigma_eq_prod n hA.1] at h1
    exact h1
  have hsplitS := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun x => S x (n.factorization x))
  have hsplitU := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun x => U x (n.factorization x))
  rw [hsplitS, hsplitU] at hsig
  have hsig' : S P (n.factorization P)
        * ∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q)
      = U P (n.factorization P)
        * (2 * ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q)) := by
    rw [hsig]; ring
  have hmod : (S P (n.factorization P)
        * ∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q)) % P
      = (U P (n.factorization P)
        * (2 * ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q))) % P := by
    rw [hsig']
  rw [Nat.mul_mod, hSP, one_mul, Nat.mod_mod,
    Nat.mul_mod, hUP, one_mul, Nat.mod_mod] at hmod
  exact hmod

/-- If `e_P ≥ 2` then `P` is strictly less than the unitary product
of the remaining prime factors. -/
theorem prime_lt_prod_U_rest {n : ℕ} (hA : A n) {P : ℕ}
    (hP : P ∈ n.primeFactors) (he : 2 ≤ n.factorization P) :
    P < ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q) := by
  have hn0 : n ≠ 0 := hA.1.ne'
  have hPprime : P.Prime := (Nat.mem_primeFactors.mp hP).1
  have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hP
    (fun x => R x (n.factorization x))
  rw [prod_R_eq_two hA] at hsplit
  have hRgt : 1 < R P (n.factorization P) := by
    have hge : R P 2 ≤ R P (n.factorization P) := by
      have h := R_mono (p := P) hPprime.two_le (e := 2) (by norm_num)
        (n.factorization P - 2)
      rwa [show 2 + (n.factorization P - 2) = n.factorization P by omega] at h
    have h2gt : 1 < R P 2 := by
      have hge1 := R_ge_one (p := P) (e := 2) (by norm_num)
      have hne : R P 2 ≠ 1 := by
        intro h
        rw [R_eq_one_iff hPprime (by norm_num : (1 : ℕ) ≤ 2)] at h
        norm_num at h
      exact lt_of_le_of_ne hge1 (Ne.symm hne)
    exact lt_of_lt_of_le h2gt hge
  have hRpos : (0 : ℚ) < R P (n.factorization P) := lt_trans (by norm_num) hRgt
  have hRlt : R P (n.factorization P) < 2 := by
    have h := R_lt (p := P) (e := n.factorization P) hPprime.two_le
      (show 1 ≤ n.factorization P by omega)
    have hP1 : (0 : ℚ) < (P : ℚ) - 1 := by
      have h2P : (2 : ℚ) ≤ P := by exact_mod_cast hPprime.two_le
      linarith
    have hle : (P : ℚ) / ((P : ℚ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hP1]
      have h2P : (2 : ℚ) ≤ P := by exact_mod_cast hPprime.two_le
      linarith
    exact lt_of_lt_of_le h hle
  have hrest_eq : ∏ q ∈ n.primeFactors \ {P}, R q (n.factorization q)
      = 2 / R P (n.factorization P) := by
    rw [eq_div_iff (ne_of_gt hRpos), mul_comm]
    exact hsplit.symm
  have hrest_lt : ∏ q ∈ n.primeFactors \ {P}, R q (n.factorization q) < 2 := by
    rw [hrest_eq, div_lt_iff₀ hRpos]
    linarith [hRgt]
  have hrest_gt : 1 < ∏ q ∈ n.primeFactors \ {P}, R q (n.factorization q) := by
    rw [hrest_eq, lt_div_iff₀ hRpos]
    linarith [hRlt]
  have hcast : ∏ q ∈ n.primeFactors \ {P}, R q (n.factorization q)
      = ((∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q) : ℕ) : ℚ)
        / ((∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q) : ℕ) : ℚ) := by
    show ∏ q ∈ n.primeFactors \ {P},
          ((S q (n.factorization q) : ℚ) / (U q (n.factorization q) : ℚ))
        = _
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
  have hUpos : (0 : ℚ)
      < ((∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q) : ℕ) : ℚ) := by
    have hpos : 0 < ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q) :=
      Finset.prod_pos (fun q _ => U_pos q (n.factorization q))
    exact_mod_cast hpos
  have hlt : ((∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q) : ℕ) : ℚ)
      < 2 * ((∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q) : ℕ) : ℚ) := by
    rw [hcast] at hrest_lt
    exact (div_lt_iff₀ hUpos).mp hrest_lt
  have hgt : ((∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q) : ℕ) : ℚ)
      < ((∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q) : ℕ) : ℚ) := by
    rw [hcast] at hrest_gt
    have h := (lt_div_iff₀ hUpos).mp hrest_gt
    linarith [h]
  have hltN : ∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q)
      < 2 * ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q) := by
    exact_mod_cast hlt
  have hgtN : ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q)
      < ∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q) := by
    exact_mod_cast hgt
  have hmod : (∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q))
      ≡ 2 * ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q) [MOD P] :=
    prod_S_modEq hA hP
  have hdvd : P ∣ 2 * ∏ q ∈ n.primeFactors \ {P}, U q (n.factorization q)
      - ∏ q ∈ n.primeFactors \ {P}, S q (n.factorization q) :=
    (Nat.modEq_iff_dvd' (by omega)).mp hmod
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
