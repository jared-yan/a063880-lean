/-
Sol63880Part33.lean — Lemma A: the deficit / integrality-gap exponent cap
(GPT round 3, verified 2026-12-04 by independent re-derivation and exact
numeric checks).

For a finite nonempty set `t` of integers `≥ 11` whose local ratios
multiply to `100 / 91`, some prime in the set has a capped exponent:
`q ^ (e q) < 100 * t.card * ∏ p ∈ t, p`. The product on the right runs
over the primes only, so iterating this lemma (with the peeling variant,
Lemma B) caps every exponent once the prime set is fixed.

The mechanism: write `R p e = (p / (p - 1)) * (1 - delta p e)` with
`delta p e = (p + 1) / (p * U p e)`. The gap `1 - ∏ (1 - delta)` is a
rational with a positive-integer numerator over `91 * ∏ p`, hence at
least `1 / (91 * ∏ p)`; Weierstrass turns the gap into a lower bound on
`∑ delta`, and averaging produces one large `delta`, i.e. one small
`U q (e q)`, i.e. one capped exponent.

Solver of record: Muse.
-/

import Sol63880Part32b

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace Muse

/-- The deficit of the local ratio below its ceiling `p / (p - 1)`:
`R p e = (p / (p - 1)) * (1 - delta p e)`. -/
def delta (p e : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) * (U p e : ℚ))

theorem delta_pos {p e : ℕ} (hp : 2 ≤ p) : 0 < delta p e := by
  unfold delta
  apply div_pos
  · positivity
  · exact mul_pos (by exact_mod_cast (by omega : 0 < p))
      (by exact_mod_cast U_pos p e)

theorem U_cast {p e : ℕ} : (U p e : ℚ) = 1 + (p : ℚ) ^ e := by
  unfold U
  push_cast
  ring

theorem delta_lt_one {p e : ℕ} (hp : 2 ≤ p) : delta p e < 1 := by
  have hpU : (0 : ℚ) < (p : ℚ) * (U p e : ℚ) :=
    mul_pos (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast U_pos p e)
  unfold delta
  rw [div_lt_one hpU, U_cast]
  have hpow : (p : ℚ) ≤ (p : ℚ) ^ (e + 1) := by
    nth_rewrite 1 [← pow_one (p : ℚ)]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (Nat.le_add_left 1 e)
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have h1 : (p : ℚ) * (1 + (p : ℚ) ^ e) = (p : ℚ) + (p : ℚ) ^ (e + 1) := by ring
  rw [h1]
  linarith

/-- The deficit identity: `R p e` is its ceiling times `1 - delta p e`. -/
theorem R_eq_ceiling_mul_one_sub_delta {p e : ℕ} (hp : 2 ≤ p) :
    R p e = ((p : ℚ) / ((p : ℚ) - 1)) * (1 - delta p e) := by
  obtain ⟨w, rfl⟩ : ∃ w, p = w + 1 := ⟨p - 1, by omega⟩
  have hw1 : (1 : ℚ) ≤ (w : ℚ) + 1 := by
    have h0 : (0 : ℚ) ≤ (w : ℚ) := by exact_mod_cast Nat.zero_le w
    linarith
  have hw0 : (w : ℚ) ≠ 0 := by
    have : w ≠ 0 := by omega
    exact_mod_cast this
  have hp0 : ((w : ℚ) + 1) ≠ 0 := ne_of_gt (by linarith)
  have hU0 : (U (w + 1) e : ℚ) ≠ 0 := by exact_mod_cast (U_pos (w + 1) e).ne'
  have hUeq : (U (w + 1) e : ℚ) = 1 + ((w : ℚ) + 1) ^ e := by
    rw [U_cast]
    push_cast
    ring
  -- Key identity: `w * S (w + 1) e + 1 = (w + 1) ^ (e + 1)` in ℚ.
  have hkey : (w : ℚ) * (S (w + 1) e : ℚ) + 1 = ((w : ℚ) + 1) ^ (e + 1) := by
    have h := S_mul_pred (w + 1) e (by omega)
    rw [Nat.add_sub_cancel] at h
    have hX : 1 ≤ (w + 1) ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : S (w + 1) e * w + 1 = (w + 1) ^ (e + 1) := by omega
    have hc : ((S (w + 1) e * w + 1 : ℕ) : ℚ) = (((w + 1) ^ (e + 1) : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast at hc
    rw [mul_comm] at hc
    exact hc
  -- Step 1: `1 - delta = ((p - 1) * S) / (p * U)`.
  have h1 : (1 : ℚ) - delta (w + 1) e
      = ((w : ℚ) * (S (w + 1) e : ℚ)) / (((w : ℚ) + 1) * (U (w + 1) e : ℚ)) := by
    have hkey' : (w : ℚ) * (S (w + 1) e : ℚ)
        = ((w : ℚ) + 1) * (U (w + 1) e : ℚ) - ((w : ℚ) + 1 + 1) := by
      rw [hUeq]
      linear_combination hkey
    unfold delta
    rw [show ((w + 1 : ℕ) : ℚ) = (w : ℚ) + 1 by push_cast; ring] at *
    rw [hkey', sub_div, div_self (mul_ne_zero hp0 hU0)]
  -- Step 2: ceiling times that quotient is `S / U = R`.
  have h2 : ((w : ℚ) + 1) / (w : ℚ)
        * (((w : ℚ) * (S (w + 1) e : ℚ)) / (((w : ℚ) + 1) * (U (w + 1) e : ℚ)))
      = (S (w + 1) e : ℚ) / (U (w + 1) e : ℚ) := by
    field_simp
  rw [h1]
  show R (w + 1) e = _
  unfold R
  rw [show ((w + 1 : ℕ) : ℚ) = (w : ℚ) + 1 by push_cast; ring,
    show ((w : ℚ) + 1) - 1 = (w : ℚ) by ring]
  exact h2.symm

/-- Weierstrass: for `0 ≤ δᵢ ≤ 1`, `∏ (1 - δᵢ) ≥ 1 - ∑ δᵢ`. -/
theorem weierstrass_prod {ι : Type*} [DecidableEq ι] (t : Finset ι) (δ : ι → ℚ)
    (h0 : ∀ i ∈ t, 0 ≤ δ i) (h1 : ∀ i ∈ t, δ i ≤ 1) :
    1 - ∑ i ∈ t, δ i ≤ ∏ i ∈ t, (1 - δ i) := by
  induction t using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hδa : 0 ≤ 1 - δ a := sub_nonneg.mpr (h1 a (Finset.mem_insert_self a t))
    have hmul : (1 - δ a) * (1 - ∑ i ∈ t, δ i) ≤ (1 - δ a) * ∏ i ∈ t, (1 - δ i) :=
      mul_le_mul_of_nonneg_left ih' hδa
    have hsum0 : 0 ≤ ∑ i ∈ t, δ i :=
      Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hδa0 : 0 ≤ δ a := h0 a (Finset.mem_insert_self a t)
    have hprod : 0 ≤ δ a * ∑ i ∈ t, δ i := mul_nonneg hδa0 hsum0
    linarith

/-- Averaging: if `c ≤ ∑ δᵢ` over a nonempty finset, some term is at
least `c / card`. -/
theorem exists_delta_ge {t : Finset ℕ} (ht : t.Nonempty) (e : ℕ → ℕ) {c : ℚ}
    (_hc : 0 < c) (h : c ≤ ∑ p ∈ t, delta p (e p)) :
    ∃ q ∈ t, c / (t.card : ℚ) ≤ delta q (e q) := by
  by_contra hcon
  push_neg at hcon
  have hsum : ∑ p ∈ t, delta p (e p) < ∑ _p ∈ t, (c / (t.card : ℚ)) :=
    Finset.sum_lt_sum_of_nonempty ht (fun p hp => hcon p hp)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hk : (t.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ht).ne'
  rw [← mul_div_assoc, mul_div_cancel_left₀ c hk] at hsum
  linarith

/-- The integrality gap: the deficits sum to at least `1 / (91 * ∏ p)`. -/
theorem lemmaA_gap {t : Finset ℕ} (ht : t.Nonempty) (hp11 : ∀ p ∈ t, 11 ≤ p)
    (e : ℕ → ℕ) (hprod : ∏ p ∈ t, R p (e p) = 100 / 91) :
    (1 : ℚ) / (91 * ((∏ p ∈ t, p : ℕ) : ℚ)) ≤ ∑ p ∈ t, delta p (e p) := by
  have hp2 : ∀ p ∈ t, 2 ≤ p := fun p hp => by have := hp11 p hp; omega
  set P : ℕ := ∏ p ∈ t, p with hPdef
  set Pm : ℕ := ∏ p ∈ t, (p - 1) with hPmdef
  have hPpos : 0 < P :=
    Finset.prod_pos (fun p hp => by have := hp11 p hp; omega)
  have hPmpos : 0 < Pm :=
    Finset.prod_pos (fun p hp => by have := hp11 p hp; omega)
  have hC : ∏ p ∈ t, ((p : ℚ) / ((p : ℚ) - 1)) = (P : ℚ) / (Pm : ℚ) := by
    rw [Finset.prod_div_distrib]
    congr 1
    · rw [Nat.cast_prod]
    · rw [Nat.cast_prod]
      exact Finset.prod_congr rfl (fun p hp => by
        rw [Nat.cast_sub (by have := hp11 p hp; omega : 1 ≤ p), Nat.cast_one])
  have hsplit : ∏ p ∈ t, R p (e p)
      = ((P : ℚ) / (Pm : ℚ)) * ∏ p ∈ t, (1 - delta p (e p)) := by
    rw [← hC, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl
      (fun p hp => R_eq_ceiling_mul_one_sub_delta (hp2 p hp))
  have hCpos : (0 : ℚ) < (P : ℚ) / (Pm : ℚ) :=
    div_pos (by exact_mod_cast hPpos) (by exact_mod_cast hPmpos)
  have hprod1 : ∏ p ∈ t, (1 - delta p (e p)) = (100 / 91) / ((P : ℚ) / (Pm : ℚ)) := by
    rw [eq_div_iff hCpos.ne', mul_comm]
    exact hsplit.symm.trans hprod
  have hlt1 : ∏ p ∈ t, (1 - delta p (e p)) < 1 := by
    obtain ⟨q, hq⟩ := ht
    have hsplit' : ∏ p ∈ t, (1 - delta p (e p))
        = (1 - delta q (e q)) * ∏ p ∈ t.erase q, (1 - delta p (e p)) :=
      (Finset.mul_prod_erase t _ hq).symm
    rw [hsplit']
    have hle1 : ∏ p ∈ t.erase q, (1 - delta p (e p)) ≤ 1 :=
      Finset.prod_le_one
        (fun p hp => sub_nonneg.mpr (delta_lt_one (hp2 p (Finset.mem_of_mem_erase hp))).le)
        (fun p hp => sub_le_self 1 (delta_pos (hp2 p (Finset.mem_of_mem_erase hp))).le)
    have h3 : (1 : ℚ) - delta q (e q) < 1 := sub_lt_self 1 (delta_pos (hp2 q hq))
    calc (1 - delta q (e q)) * ∏ p ∈ t.erase q, (1 - delta p (e p))
        ≤ (1 - delta q (e q)) * 1 :=
          mul_le_mul_of_nonneg_left hle1
            (sub_nonneg.mpr (delta_lt_one (hp2 q hq)).le)
      _ = 1 - delta q (e q) := mul_one _
      _ < 1 := h3
  have hP' : (0 : ℚ) < 91 * (P : ℚ) :=
    mul_pos (by norm_num) (by exact_mod_cast hPpos)
  have hval : (100 / 91 : ℚ) / ((P : ℚ) / (Pm : ℚ)) = (100 * (Pm : ℚ)) / (91 * (P : ℚ)) := by
    have h1 : (P : ℚ) ≠ 0 := by exact_mod_cast hPpos.ne'
    have h2 : (Pm : ℚ) ≠ 0 := by exact_mod_cast hPmpos.ne'
    field_simp
  have hnum : (1 : ℚ) ≤ 91 * (P : ℚ) - 100 * (Pm : ℚ) := by
    have hlt : (100 * (Pm : ℚ)) / (91 * (P : ℚ)) < 1 := by
      rw [← hval, ← hprod1]
      exact hlt1
    rw [div_lt_one hP'] at hlt
    have hltN : 100 * Pm < 91 * P := by exact_mod_cast hlt
    have hge : (1 : ℕ) ≤ 91 * P - 100 * Pm := by omega
    have hc : ((91 * P - 100 * Pm : ℕ) : ℚ) = 91 * (P : ℚ) - 100 * (Pm : ℚ) := by
      rw [Nat.cast_sub (by omega : 100 * Pm ≤ 91 * P)]
      push_cast
      ring
    have h1le : (1 : ℚ) ≤ ((91 * P - 100 * Pm : ℕ) : ℚ) := by exact_mod_cast hge
    rw [hc] at h1le
    exact h1le
  have hgap : (1 : ℚ) / (91 * (P : ℚ)) ≤ 1 - ∏ p ∈ t, (1 - delta p (e p)) := by
    rw [hprod1, hval]
    have hform : (1 : ℚ) - (100 * (Pm : ℚ)) / (91 * (P : ℚ))
        = (91 * (P : ℚ) - 100 * (Pm : ℚ)) / (91 * (P : ℚ)) := by
      have hne : (91 : ℚ) * (P : ℚ) ≠ 0 := hP'.ne'
      field_simp
    rw [hform]
    exact (div_le_div_iff_of_pos_right hP').mpr hnum
  have hw := weierstrass_prod t (fun p => delta p (e p))
    (fun p hp => (delta_pos (hp2 p hp)).le) (fun p hp => (delta_lt_one (hp2 p hp)).le)
  have hPform : (91 : ℚ) * ((∏ p ∈ t, p : ℕ) : ℚ) = 91 * (P : ℚ) := by
    rw [hPdef]
  rw [hPform]
  linarith

/-- **Lemma A** (deficit / integrality-gap exponent cap): if the local
ratios over a nonempty set of integers `≥ 11` multiply to `100 / 91`,
some member has a capped exponent. -/
theorem lemmaA {t : Finset ℕ} (ht : t.Nonempty) (hp11 : ∀ p ∈ t, 11 ≤ p)
    (e : ℕ → ℕ) (hprod : ∏ p ∈ t, R p (e p) = 100 / 91) :
    ∃ q ∈ t, q ^ (e q) < 100 * t.card * ∏ p ∈ t, p := by
  have hp2 : ∀ p ∈ t, 2 ≤ p := fun p hp => by have := hp11 p hp; omega
  have hPpos : 0 < ∏ p ∈ t, p :=
    Finset.prod_pos (fun p hp => by have := hp11 p hp; omega)
  have hgap := lemmaA_gap ht hp11 e hprod
  have hcpos : (0 : ℚ) < (1 : ℚ) / (91 * ((∏ p ∈ t, p : ℕ) : ℚ)) :=
    div_pos one_pos (mul_pos (by norm_num) (by exact_mod_cast hPpos))
  obtain ⟨q, hq, hqge⟩ := exists_delta_ge ht e hcpos hgap
  refine ⟨q, hq, ?_⟩
  -- Unpack `delta q (e q) ≥ (1 / (91 * P)) / card` into the cap.
  have hk : (t.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ht).ne'
  have hq2 : 2 ≤ q := hp2 q hq
  have hq11 : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hp11 q hq
  have hUq : (0 : ℚ) < (U q (e q) : ℚ) := by exact_mod_cast U_pos q (e q)
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hPq : (0 : ℚ) < ((∏ p ∈ t, p : ℕ) : ℚ) := by exact_mod_cast hPpos
  have hkpos : (0 : ℚ) < (t.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ht
  have hδ : (1 : ℚ) / (91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ))
      ≤ ((q : ℚ) + 1) / ((q : ℚ) * (U q (e q) : ℚ)) := by
    have hform : (1 : ℚ) / (91 * ((∏ p ∈ t, p : ℕ) : ℚ)) / (t.card : ℚ)
        = 1 / (91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ)) := by
      rw [div_div]
    rw [← hform]
    calc (1 : ℚ) / (91 * ((∏ p ∈ t, p : ℕ) : ℚ)) / (t.card : ℚ)
        ≤ delta q (e q) := hqge
      _ = ((q : ℚ) + 1) / ((q : ℚ) * (U q (e q) : ℚ)) := rfl
  have hcross : (q : ℚ) * (U q (e q) : ℚ)
      ≤ 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) * ((q : ℚ) + 1) := by
    have hpos1 : (0 : ℚ) < 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) :=
      mul_pos (mul_pos (by norm_num) hPq) hkpos
    have hpos2 : (0 : ℚ) < (q : ℚ) * (U q (e q) : ℚ) := mul_pos hqpos hUq
    rw [div_le_div_iff₀ hpos1 hpos2] at hδ
    linarith
  have hUgt : (q : ℚ) ^ (e q) < (U q (e q) : ℚ) := by
    rw [U_cast]
    have : (0 : ℚ) < 1 := one_pos
    linarith
  have hqq : (q : ℚ) * (q : ℚ) ^ (e q)
      < 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) * ((q : ℚ) + 1) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hUgt hqpos) hcross
  have hbound2 : (q : ℚ) ^ (e q)
      < 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) * ((q : ℚ) + 1) / (q : ℚ) := by
    rw [lt_div_iff₀ hqpos]
    linarith
  have hqq2 : ((q : ℚ) + 1) / (q : ℚ) ≤ 12 / 11 := by
    rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℚ) < 11)]
    linarith
  have hX : (0 : ℚ) ≤ 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) :=
    (mul_pos (mul_pos (by norm_num) hPq) hkpos).le
  have hbound3 : 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) * ((q : ℚ) + 1) / (q : ℚ)
      ≤ 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) * (12 / 11) := by
    calc 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) * ((q : ℚ) + 1) / (q : ℚ)
        = 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) * (((q : ℚ) + 1) / (q : ℚ)) := by
          ring
      _ ≤ 91 * ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) * (12 / 11) :=
          mul_le_mul_of_nonneg_left hqq2 hX
  have hkP : (0 : ℚ) < ((∏ p ∈ t, p : ℕ) : ℚ) * (t.card : ℚ) := mul_pos hPq hkpos
  have hbound4 : (q : ℚ) ^ (e q)
      < 100 * (t.card : ℚ) * ((∏ p ∈ t, p : ℕ) : ℚ) := by
    linarith
  exact_mod_cast hbound4

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
