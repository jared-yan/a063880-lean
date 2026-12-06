/-
Sol63880Part36.lean — BOUNDARY-01 preamble: the residual deficit
machinery for the ω = 3 certificate (Muse, 2026-12-05).

Part 33's Lemma A is stated only for the full target `100 / 91`. The
ω = 3 recursion fixes one prime at a time and applies the same deficit
argument to the residual target `τ`, so this part proves the τ-general
forms once: residual averaging (`exists_delta_ge_of_prod_eq`), deficit
antitonicity in the exponent and the resulting exponent cap
(`delta_le_of_exp_le`, `exp_le_of_delta_ge`), and the uniform deficit
bound `delta p e ≤ 2 / p ^ 2` with its prime cap
(`sq_le_of_delta_ge`), which bounds a symbolic prime from a deficit
lower bound without enumerating it.

Solver of record: Muse.
-/

import Sol63880Part35

namespace Muse

/-- Residual averaging: if the local ratios over a nonempty finset `t`
of integers ≥ 11 multiply to `τ`, strictly below the ceiling product,
then some `q ∈ t` has deficit at least `(1 - τ / ∏C) / card t`. -/
theorem exists_delta_ge_of_prod_eq {t : Finset ℕ} (ht : t.Nonempty)
    (hp11 : ∀ p ∈ t, 11 ≤ p) (e : ℕ → ℕ) {τ : ℚ}
    (hprod : ∏ p ∈ t, R p (e p) = τ)
    (hlt : τ < ∏ p ∈ t, ((p : ℚ) / ((p : ℚ) - 1))) :
    ∃ q ∈ t, (1 - τ / ∏ p ∈ t, ((p : ℚ) / ((p : ℚ) - 1))) / (t.card : ℚ)
      ≤ delta q (e q) := by
  set Cprod : ℚ := ∏ p ∈ t, ((p : ℚ) / ((p : ℚ) - 1)) with hCdef
  have hCpos : 0 < Cprod := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast (by have := hp11 p hp; omega : 2 ≤ p)
    apply div_pos (by linarith)
    linarith
  have hfactor : ∏ p ∈ t, R p (e p)
      = Cprod * ∏ p ∈ t, (1 - delta p (e p)) := by
    have h1 : ∏ p ∈ t, R p (e p)
        = ∏ p ∈ t, (((p : ℚ) / ((p : ℚ) - 1)) * (1 - delta p (e p))) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact R_eq_ceiling_mul_one_sub_delta (by have := hp11 p hp; omega)
    calc ∏ p ∈ t, R p (e p)
        = ∏ p ∈ t, (((p : ℚ) / ((p : ℚ) - 1)) * (1 - delta p (e p))) := h1
      _ = Cprod * ∏ p ∈ t, (1 - delta p (e p)) := Finset.prod_mul_distrib
  have hprodeq : ∏ p ∈ t, (1 - delta p (e p)) = τ / Cprod := by
    have hτ : Cprod * ∏ p ∈ t, (1 - delta p (e p)) = τ := by
      rw [← hfactor]; exact hprod
    field_simp [ne_of_gt hCpos]
    linarith [hτ]
  have hsum : (1 - τ / Cprod) ≤ ∑ p ∈ t, delta p (e p) := by
    have hw := weierstrass_prod t (fun p => delta p (e p))
      (fun p hp => (delta_pos (by have := hp11 p hp; omega)).le)
      (fun p hp => (delta_lt_one (by have := hp11 p hp; omega)).le)
    rw [hprodeq] at hw
    linarith [hw]
  have hcpos : 0 < 1 - τ / Cprod := by
    rw [sub_pos, div_lt_one hCpos]
    exact hlt
  exact exists_delta_ge ht e hcpos hsum

/-- The deficit is antitone in the exponent: a larger exponent has a
larger `U`, hence a smaller deficit. -/
theorem delta_le_of_exp_le {p : ℕ} (hp : 2 ≤ p) {a b : ℕ} (h : a ≤ b) :
    delta p b ≤ delta p a := by
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hU : (U p a : ℚ) ≤ (U p b : ℚ) := by
    rw [U_cast, U_cast]
    have hpow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) h
    linarith
  have hUpos : (0 : ℚ) < (U p a : ℚ) := by exact_mod_cast U_pos p a
  unfold delta
  apply div_le_div_of_nonneg_left (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1)
    (mul_pos hp0 hUpos)
  exact mul_le_mul_of_nonneg_left hU hp0.le

/-- Exponent cap from a deficit lower bound: if `delta p (K+1)` is
already below `c`, any exponent with deficit at least `c` is ≤ `K`. -/
theorem exp_le_of_delta_ge {p K : ℕ} (hp : 2 ≤ p) {e : ℕ} {c : ℚ}
    (hc : c ≤ delta p e) (hK : delta p (K + 1) < c) : e ≤ K := by
  by_contra h
  push_neg at h
  have hle : delta p e ≤ delta p (K + 1) := delta_le_of_exp_le hp (by omega)
  linarith

/-- Uniform deficit bound: for `e ≥ 2`, `delta p e ≤ 2 / p ^ 2`. -/
theorem delta_le_two_div_sq {p : ℕ} (hp : 2 ≤ p) {e : ℕ} (he : 2 ≤ e) :
    delta p e ≤ 2 / (p : ℚ) ^ 2 := by
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hU : (p : ℚ) ^ 2 ≤ (U p e : ℚ) := by
    rw [U_cast]
    have h1 : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ e := pow_le_pow_right₀ hp1 he
    linarith
  have hden : (p : ℚ) * (p : ℚ) ^ 2 ≤ (p : ℚ) * (U p e : ℚ) :=
    mul_le_mul_of_nonneg_left hU hp0.le
  have hp2 : (0 : ℚ) < (p : ℚ) ^ 2 := pow_pos hp0 2
  have step1 : delta p e ≤ ((p : ℚ) + 1) / ((p : ℚ) * (p : ℚ) ^ 2) := by
    unfold delta
    apply div_le_div_of_nonneg_left (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1)
      (mul_pos hp0 hp2)
    exact hden
  have step2 : ((p : ℚ) + 1) / ((p : ℚ) * (p : ℚ) ^ 2) ≤ 2 / (p : ℚ) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hp0 hp2) hp2]
    have h23 : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ 3 :=
      pow_le_pow_right₀ hp1 (by norm_num)
    have e1 : ((p : ℚ) + 1) * (p : ℚ) ^ 2 = (p : ℚ) ^ 3 + (p : ℚ) ^ 2 := by ring
    have e2 : 2 * ((p : ℚ) * (p : ℚ) ^ 2) = 2 * (p : ℚ) ^ 3 := by ring
    rw [e1, e2]
    linarith [h23]
  exact le_trans step1 step2

/-- Prime cap from a deficit lower bound: if `delta p e ≥ c > 0` with
`e ≥ 2`, then `p ^ 2 ≤ 2 / c` (as rationals). -/
theorem sq_le_of_delta_ge {p : ℕ} (hp : 2 ≤ p) {e : ℕ} (he : 2 ≤ e) {c : ℚ}
    (hc : c ≤ delta p e) (hcpos : 0 < c) : (p : ℚ) ^ 2 ≤ 2 / c := by
  have h : c ≤ 2 / (p : ℚ) ^ 2 := le_trans hc (delta_le_two_div_sq hp he)
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (0 : ℚ) < (p : ℚ) ^ 2 := pow_pos hp0 2
  have h2 : c * (p : ℚ) ^ 2 ≤ 2 := by
    have h3 : c * (p : ℚ) ^ 2 ≤ (2 / (p : ℚ) ^ 2) * (p : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h hp2.le
    have h4 : (2 / (p : ℚ) ^ 2) * (p : ℚ) ^ 2 = 2 := by
      field_simp [ne_of_gt hp2]
    rwa [h4] at h3
  have hgoal : (p : ℚ) ^ 2 * c ≤ 2 := by linarith [h2]
  rw [le_div_iff₀ hcpos]
  exact hgoal

end Muse

-- cache-bust 2026-12-06: force rebuild after stale-olean cache poisoning

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
