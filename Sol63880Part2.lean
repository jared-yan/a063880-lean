/-
Part 2 (draft): the rational ratio framework for A063880.
Imports the frozen, verified base module `Sol63880Base`.
-/
import Sol63880Base
import Mathlib.Algebra.Ring.GeomSum

open OeisA63880

namespace Muse

open scoped ArithmeticFunction.sigma

/-- Local sigma sum at a prime power. -/
def S (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

/-- Local unitary sigma at a prime power. -/
def U (p e : ℕ) : ℕ := 1 + p ^ e

/-- The local ratio `R(p, e) = σ(p^e) / usigma(p^e)` as a rational. -/
def R (p e : ℕ) : ℚ := (S p e : ℚ) / (U p e : ℚ)

theorem S_pos (p e : ℕ) : 0 < S p e := by
  have h : p ^ 0 ≤ S p e :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (p ^ i))
      (Finset.mem_range.mpr (Nat.succ_pos e))
  rw [pow_zero] at h
  exact h

theorem U_pos (p e : ℕ) : 0 < U p e := by unfold U; omega

theorem U_le_S {p e : ℕ} (he : 1 ≤ e) : U p e ≤ S p e := by
  have hsub : ({0, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le (p ^ i))
  rwa [Finset.sum_pair (by omega : (0 : ℕ) ≠ e), pow_zero] at h

theorem S_eq_U_of_eq_one {p : ℕ} : S p 1 = U p 1 := by
  simp [S, U, Finset.sum_range_succ]

theorem U_lt_S {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) : U p e < S p e := by
  have hsub : ({0, 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    rcases hx with rfl | rfl | rfl <;> omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le (p ^ i))
  have hsum : ∑ i ∈ ({0, 1, e} : Finset ℕ), p ^ i = 1 + p + p ^ e := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    ring
  rw [hsum] at h
  have hp2 : 0 < p := hp.pos
  have hS : S p e = ∑ i ∈ Finset.range (e + 1), p ^ i := rfl
  have hU : U p e = 1 + p ^ e := rfl
  rw [hU, hS]
  omega

theorem S_eq_U_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : S p e = U p e ↔ e = 1 := by
  constructor
  · intro h
    by_contra hne
    have he2 : 2 ≤ e := by omega
    have hlt := U_lt_S hp he2
    omega
  · intro h
    rw [h]
    exact S_eq_U_of_eq_one

theorem R_ge_one {p e : ℕ} (he : 1 ≤ e) : 1 ≤ R p e := by
  have hU : (0 : ℚ) < U p e := by exact_mod_cast U_pos p e
  unfold R
  rw [le_div_iff₀ hU, one_mul]
  exact_mod_cast U_le_S he

theorem R_eq_one_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : R p e = 1 ↔ e = 1 := by
  have hU : (U p e : ℚ) ≠ 0 := by exact_mod_cast (U_pos p e).ne'
  unfold R
  rw [div_eq_one_iff_eq hU]
  constructor
  · intro h
    exact (S_eq_U_iff hp he).1 (by exact_mod_cast h)
  · intro h
    exact_mod_cast (S_eq_U_iff hp he).2 h

/-- The cast of `S p e` as a geometric sum in `ℚ`. -/
theorem S_cast (p e : ℕ) : (S p e : ℚ) = ∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i := by
  simp [S]

/-- `R` is strictly increasing in the exponent (for `p ≥ 2`, `e ≥ 1`). -/
theorem R_strictMono {p : ℕ} (hp : 2 ≤ p) {e : ℕ} (he : 1 ≤ e) : R p e < R p (e + 1) := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hU1 : (0 : ℚ) < U p e := by exact_mod_cast U_pos p e
  have hU2 : (0 : ℚ) < U p (e + 1) := by exact_mod_cast U_pos p (e + 1)
  have hS : (S p (e + 1) : ℚ) = (S p e : ℚ) + (p : ℚ) ^ (e + 1) := by
    rw [S_cast, S_cast, Finset.sum_range_succ]
  have key : (S p e : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    rw [S_cast]
    exact geom_sum_mul (p : ℚ) (e + 1)
  have hdiff : (S p (e + 1) : ℚ) * (U p e : ℚ)
      = (S p e : ℚ) * (U p (e + 1) : ℚ) + ((p : ℚ) ^ (e + 1) + (p : ℚ) ^ e) := by
    rw [hS]
    simp only [U, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    linear_combination -((p : ℚ) ^ e) * key
  have hpos : (0 : ℚ) < (p : ℚ) ^ (e + 1) + (p : ℚ) ^ e := by positivity
  have hlt : (S p e : ℚ) * (U p (e + 1) : ℚ) < (S p (e + 1) : ℚ) * (U p e : ℚ) := by
    rw [hdiff]; linarith
  unfold R
  rw [div_lt_div_iff₀ hU1 hU2]
  exact hlt

/-- The universal upper bound `R(p, e) < p / (p - 1)`. -/
theorem R_lt {p : ℕ} (hp : 2 ≤ p) {e : ℕ} (_he : 1 ≤ e) : R p e < (p : ℚ) / ((p : ℚ) - 1) := by
  have hpQ : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have hU : (0 : ℚ) < U p e := by exact_mod_cast U_pos p e
  have key : (S p e : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    rw [S_cast]
    exact geom_sum_mul (p : ℚ) (e + 1)
  have hlt : (S p e : ℚ) * ((p : ℚ) - 1) < (p : ℚ) * (U p e : ℚ) := by
    have hpow : (0 : ℚ) < (p : ℚ) ^ e := by positivity
    simp only [U, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [key, pow_succ]
    nlinarith [hpow]
  unfold R
  rw [div_lt_div_iff₀ hU (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
  exact hlt

theorem factorization_pos_of_mem {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p := by
  have hdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
  have h : n.factorization p ≠ 0 := by
    intro h0
    rw [Nat.factorization_eq_zero_iff] at h0
    rcases h0 with hnp | hnd | hn0
    · exact hnp (Nat.mem_primeFactors.mp hp).1
    · exact hnd hdvd
    · exact hn hn0
  omega

/-- **Master equation.** Under `A n`, the local ratios multiply to `2`. -/
theorem prod_R_eq_two {n : ℕ} (hA : A n) :
    ∏ p ∈ n.primeFactors, R p (n.factorization p) = 2 := by
  have hn : n ≠ 0 := hA.1.ne'
  have hsig : (σ 1 n : ℚ) = ∏ p ∈ n.primeFactors, (S p (n.factorization p) : ℚ) := by
    rw [sigma_eq_prod hn]
    push_cast
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [S_cast]
  have hus : (usigma n : ℚ) = ∏ p ∈ n.primeFactors, (U p (n.factorization p) : ℚ) := by
    rw [usigma_eq_prod n hA.1, Nat.cast_prod]
    exact Finset.prod_congr rfl (fun p _ => rfl)
  have hprod : ∏ p ∈ n.primeFactors, R p (n.factorization p)
      = (∏ p ∈ n.primeFactors, (S p (n.factorization p) : ℚ))
        / ∏ p ∈ n.primeFactors, (U p (n.factorization p) : ℚ) := by
    simp only [R, Finset.prod_div_distrib]
  have hUne : ∏ p ∈ n.primeFactors, (U p (n.factorization p) : ℚ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun p _ => ?_)
    exact_mod_cast (U_pos p _).ne'
  have h2 : (σ 1 n : ℚ) = 2 * (usigma n : ℚ) := by exact_mod_cast hA.2
  rw [hprod, ← hsig, h2, hus, mul_div_assoc, div_self hUne, mul_one]

/-- Specific values used in the classification. -/
theorem R_two_two : R 2 2 = 7 / 5 := by norm_num [R, S, U, Finset.sum_range_succ]
theorem R_two_three : R 2 3 = 5 / 3 := by norm_num [R, S, U, Finset.sum_range_succ]
theorem R_three_two : R 3 2 = 13 / 10 := by norm_num [R, S, U, Finset.sum_range_succ]
theorem R_three_three : R 3 3 = 10 / 7 := by norm_num [R, S, U, Finset.sum_range_succ]

end Muse

-- cache-bust 2026-12-06: force rebuild after stale-olean cache poisoning

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
