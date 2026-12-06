/-
Sol63880Part34.lean — Lemma B: the peeling exponent cap (GPT round 3,
verified 2026-12-04).

Peeling variant of Lemma A: split the index set as `t = (t \ J) ∪ J`,
keep the factors over `t \ J` exact (`S` and `U`), and run the deficit
argument over `J` only. With
`A = (∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p)`, some `q ∈ J` satisfies
`q ^ (e q) < 100 * J.card * A`. Taking `J = {q}` peels one prime at a
time, so iterating over all primes caps every exponent once the prime
set is fixed. The corollary `lemmaB'` bounds `S p e < (11 / 10) * p ^ e`
for `p ≥ 11`, giving the closed form with `(11 / 10) ^ (t \ J).card`.

Solver of record: Muse.
-/

import Sol63880Part33

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace Muse

/-- The peeling gap: deficits over `J` sum to at least `1 / (91 * A)`,
where `A` mixes exact `S` factors on `t \ J` with primes on `J`. -/
theorem lemmaB_gap {t J : Finset ℕ} (hJ : J ⊆ t) (hJne : J.Nonempty)
    (hp11 : ∀ p ∈ t, 11 ≤ p) (e : ℕ → ℕ)
    (hprod : ∏ p ∈ t, R p (e p) = 100 / 91) :
    (1 : ℚ) / (91 * (((∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p) : ℕ) : ℚ))
      ≤ ∑ p ∈ J, delta p (e p) := by
  have hp2 : ∀ p ∈ t, 2 ≤ p := fun p hp => by have := hp11 p hp; omega
  have hp2J : ∀ p ∈ J, 2 ≤ p := fun p hp => hp2 p (hJ hp)
  set A : ℕ := (∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p) with hAdef
  set B : ℕ := (∏ p ∈ t \ J, U p (e p)) * (∏ p ∈ J, (p - 1)) with hBdef
  have hApos : 0 < A := by
    apply Nat.mul_pos
    · exact Finset.prod_pos (fun p _ => S_pos p (e p))
    · exact Finset.prod_pos (fun p hp => by have := hp11 p (hJ hp); omega)
  have hBpos : 0 < B := by
    apply Nat.mul_pos
    · exact Finset.prod_pos (fun p _ => U_pos p (e p))
    · exact Finset.prod_pos (fun p hp => by have := hp11 p (hJ hp); omega)
  have hI : ∏ p ∈ t \ J, R p (e p)
      = ((∏ p ∈ t \ J, S p (e p) : ℕ) : ℚ)
        / ((∏ p ∈ t \ J, U p (e p) : ℕ) : ℚ) := by
    simp only [R, Finset.prod_div_distrib, Nat.cast_prod]
  have hCJ : ∏ p ∈ J, ((p : ℚ) / ((p : ℚ) - 1))
      = ((∏ p ∈ J, p : ℕ) : ℚ) / ((∏ p ∈ J, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib]
    congr 1
    · rw [Nat.cast_prod]
    · rw [Nat.cast_prod]
      exact Finset.prod_congr rfl (fun p hp => by
        rw [Nat.cast_sub (by have := hp11 p (hJ hp); omega : 1 ≤ p), Nat.cast_one])
  have hsplitJ : ∏ p ∈ J, R p (e p)
      = (((∏ p ∈ J, p : ℕ) : ℚ) / ((∏ p ∈ J, (p - 1) : ℕ) : ℚ))
        * ∏ p ∈ J, (1 - delta p (e p)) := by
    rw [← hCJ, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl
      (fun p hp => R_eq_ceiling_mul_one_sub_delta (hp2J p hp))
  have hsplit : ∏ p ∈ t, R p (e p)
      = ((A : ℚ) / (B : ℚ)) * ∏ p ∈ J, (1 - delta p (e p)) := by
    have h := Finset.prod_sdiff hJ (f := fun p => R p (e p))
    rw [← h, hI, hsplitJ]
    have hU0 : ((∏ p ∈ t \ J, U p (e p) : ℕ) : ℚ) ≠ 0 := by
      have hpos : 0 < ∏ p ∈ t \ J, U p (e p) :=
        Finset.prod_pos (fun p _ => U_pos p (e p))
      exact_mod_cast hpos.ne'
    have hPm0 : ((∏ p ∈ J, (p - 1) : ℕ) : ℚ) ≠ 0 := by
      have hpos : 0 < ∏ p ∈ J, (p - 1) :=
        Finset.prod_pos (fun p hp => by have := hp11 p (hJ hp); omega)
      exact_mod_cast hpos.ne'
    rw [hAdef, hBdef, Nat.cast_mul, Nat.cast_mul]
    field_simp
  have hCpos : (0 : ℚ) < (A : ℚ) / (B : ℚ) :=
    div_pos (by exact_mod_cast hApos) (by exact_mod_cast hBpos)
  have hprod1 : ∏ p ∈ J, (1 - delta p (e p)) = (100 / 91) / ((A : ℚ) / (B : ℚ)) := by
    rw [eq_div_iff hCpos.ne', mul_comm]
    exact hsplit.symm.trans hprod
  have hlt1 : ∏ p ∈ J, (1 - delta p (e p)) < 1 := by
    obtain ⟨q, hq⟩ := hJne
    have hsplit' : ∏ p ∈ J, (1 - delta p (e p))
        = (1 - delta q (e q)) * ∏ p ∈ J.erase q, (1 - delta p (e p)) :=
      (Finset.mul_prod_erase J _ hq).symm
    rw [hsplit']
    have hle1 : ∏ p ∈ J.erase q, (1 - delta p (e p)) ≤ 1 :=
      Finset.prod_le_one
        (fun p hp => sub_nonneg.mpr
          (delta_lt_one (hp2J p (Finset.mem_of_mem_erase hp))).le)
        (fun p hp => sub_le_self 1
          (delta_pos (hp2J p (Finset.mem_of_mem_erase hp))).le)
    have h3 : (1 : ℚ) - delta q (e q) < 1 := sub_lt_self 1 (delta_pos (hp2J q hq))
    calc (1 - delta q (e q)) * ∏ p ∈ J.erase q, (1 - delta p (e p))
        ≤ (1 - delta q (e q)) * 1 :=
          mul_le_mul_of_nonneg_left hle1
            (sub_nonneg.mpr (delta_lt_one (hp2J q hq)).le)
      _ = 1 - delta q (e q) := mul_one _
      _ < 1 := h3
  have hA' : (0 : ℚ) < 91 * (A : ℚ) :=
    mul_pos (by norm_num) (by exact_mod_cast hApos)
  have hval : (100 / 91 : ℚ) / ((A : ℚ) / (B : ℚ)) = (100 * (B : ℚ)) / (91 * (A : ℚ)) := by
    have h1 : (A : ℚ) ≠ 0 := by exact_mod_cast hApos.ne'
    have h2 : (B : ℚ) ≠ 0 := by exact_mod_cast hBpos.ne'
    field_simp
  have hnum : (1 : ℚ) ≤ 91 * (A : ℚ) - 100 * (B : ℚ) := by
    have hlt : (100 * (B : ℚ)) / (91 * (A : ℚ)) < 1 := by
      rw [← hval, ← hprod1]
      exact hlt1
    rw [div_lt_one hA'] at hlt
    have hltN : 100 * B < 91 * A := by exact_mod_cast hlt
    have hge : (1 : ℕ) ≤ 91 * A - 100 * B := by omega
    have hc : ((91 * A - 100 * B : ℕ) : ℚ) = 91 * (A : ℚ) - 100 * (B : ℚ) := by
      rw [Nat.cast_sub (by omega : 100 * B ≤ 91 * A)]
      push_cast
      ring
    have h1le : (1 : ℚ) ≤ ((91 * A - 100 * B : ℕ) : ℚ) := by exact_mod_cast hge
    rw [hc] at h1le
    exact h1le
  have hgap : (1 : ℚ) / (91 * (A : ℚ)) ≤ 1 - ∏ p ∈ J, (1 - delta p (e p)) := by
    rw [hprod1, hval]
    have hform : (1 : ℚ) - (100 * (B : ℚ)) / (91 * (A : ℚ))
        = (91 * (A : ℚ) - 100 * (B : ℚ)) / (91 * (A : ℚ)) := by
      have hne : (91 : ℚ) * (A : ℚ) ≠ 0 := hA'.ne'
      field_simp
    rw [hform]
    exact (div_le_div_iff_of_pos_right hA').mpr hnum
  have hw := weierstrass_prod J (fun p => delta p (e p))
    (fun p hp => (delta_pos (hp2J p hp)).le)
    (fun p hp => (delta_lt_one (hp2J p hp)).le)
  have hAform : (91 : ℚ) * (((∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p) : ℕ) : ℚ)
      = 91 * (A : ℚ) := by
    rw [hAdef]
  rw [hAform]
  linarith

/-- **Lemma B** (peeling exponent cap): some prime in the deficit block
`J` has its exponent capped by `100 * J.card * A`, with `A` the mixed
exact/deficit product. -/
theorem lemmaB {t J : Finset ℕ} (hJ : J ⊆ t) (hJne : J.Nonempty)
    (hp11 : ∀ p ∈ t, 11 ≤ p) (e : ℕ → ℕ)
    (hprod : ∏ p ∈ t, R p (e p) = 100 / 91) :
    ∃ q ∈ J, q ^ (e q) < 100 * J.card * ((∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p)) := by
  have hp2J : ∀ p ∈ J, 2 ≤ p := fun p hp => by have := hp11 p (hJ hp); omega
  set A : ℕ := (∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p) with hAdef
  have hApos : 0 < A := by
    rw [hAdef]
    apply Nat.mul_pos
    · exact Finset.prod_pos (fun p _ => S_pos p (e p))
    · exact Finset.prod_pos (fun p hp => by have := hp11 p (hJ hp); omega)
  have hgap := lemmaB_gap hJ hJne hp11 e hprod
  have hcpos : (0 : ℚ) < (1 : ℚ) / (91 * ((A : ℕ) : ℚ)) :=
    div_pos one_pos (mul_pos (by norm_num) (by exact_mod_cast hApos))
  have hgap' : (1 : ℚ) / (91 * ((A : ℕ) : ℚ)) ≤ ∑ p ∈ J, delta p (e p) := by
    have hAform : (91 : ℚ) * (((∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p) : ℕ) : ℚ)
        = 91 * ((A : ℕ) : ℚ) := by
      rw [hAdef]
    rwa [hAform] at hgap
  obtain ⟨q, hq, hqge⟩ := exists_delta_ge hJne e hcpos hgap'
  refine ⟨q, hq, ?_⟩
  have hk : (J.card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hJne).ne'
  have hq2 : 2 ≤ q := hp2J q hq
  have hq11 : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hp11 q (hJ hq)
  have hUq : (0 : ℚ) < (U q (e q) : ℚ) := by exact_mod_cast U_pos q (e q)
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hAq : (0 : ℚ) < ((A : ℕ) : ℚ) := by exact_mod_cast hApos
  have hkpos : (0 : ℚ) < (J.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hJne
  have hδ : (1 : ℚ) / (91 * ((A : ℕ) : ℚ) * (J.card : ℚ))
      ≤ ((q : ℚ) + 1) / ((q : ℚ) * (U q (e q) : ℚ)) := by
    have hform : (1 : ℚ) / (91 * ((A : ℕ) : ℚ)) / (J.card : ℚ)
        = 1 / (91 * ((A : ℕ) : ℚ) * (J.card : ℚ)) := by
      rw [div_div]
    rw [← hform]
    calc (1 : ℚ) / (91 * ((A : ℕ) : ℚ)) / (J.card : ℚ)
        ≤ delta q (e q) := hqge
      _ = ((q : ℚ) + 1) / ((q : ℚ) * (U q (e q) : ℚ)) := rfl
  have hcross : (q : ℚ) * (U q (e q) : ℚ)
      ≤ 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) * ((q : ℚ) + 1) := by
    have hpos1 : (0 : ℚ) < 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) :=
      mul_pos (mul_pos (by norm_num) hAq) hkpos
    have hpos2 : (0 : ℚ) < (q : ℚ) * (U q (e q) : ℚ) := mul_pos hqpos hUq
    rw [div_le_div_iff₀ hpos1 hpos2] at hδ
    linarith
  have hUgt : (q : ℚ) ^ (e q) < (U q (e q) : ℚ) := by
    rw [U_cast]
    have : (0 : ℚ) < 1 := one_pos
    linarith
  have hqq : (q : ℚ) * (q : ℚ) ^ (e q)
      < 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) * ((q : ℚ) + 1) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hUgt hqpos) hcross
  have hbound2 : (q : ℚ) ^ (e q)
      < 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) * ((q : ℚ) + 1) / (q : ℚ) := by
    rw [lt_div_iff₀ hqpos]
    linarith
  have hqq2 : ((q : ℚ) + 1) / (q : ℚ) ≤ 12 / 11 := by
    rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℚ) < 11)]
    linarith
  have hX : (0 : ℚ) ≤ 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) :=
    (mul_pos (mul_pos (by norm_num) hAq) hkpos).le
  have hbound3 : 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) * ((q : ℚ) + 1) / (q : ℚ)
      ≤ 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) * (12 / 11) := by
    calc 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) * ((q : ℚ) + 1) / (q : ℚ)
        = 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) * (((q : ℚ) + 1) / (q : ℚ)) := by
          ring
      _ ≤ 91 * ((A : ℕ) : ℚ) * (J.card : ℚ) * (12 / 11) :=
          mul_le_mul_of_nonneg_left hqq2 hX
  have hkA : (0 : ℚ) < ((A : ℕ) : ℚ) * (J.card : ℚ) := mul_pos hAq hkpos
  have hbound4 : (q : ℚ) ^ (e q)
      < 100 * (J.card : ℚ) * ((A : ℕ) : ℚ) := by
    linarith
  have hfin : ((q ^ (e q) : ℕ) : ℚ)
      < ((100 * J.card * ((∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p)) : ℕ) : ℚ) := by
    push_cast
    rw [hAdef] at hbound4
    push_cast at hbound4
    exact hbound4
  exact_mod_cast hfin

/-- Local bound feeding the closed form of Lemma B: for `p ≥ 11`,
`S p e < (11 / 10) * p ^ e` (since `S p e < (p / (p - 1)) * p ^ e` and
`p / (p - 1) ≤ 11 / 10`). -/
theorem S_lt {p e : ℕ} (hp : 11 ≤ p) : (S p e : ℚ) < (11 / 10) * (p : ℚ) ^ e := by
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (11 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hkey : (S p e : ℚ) * ((p : ℚ) - 1) + 1 = (p : ℚ) ^ (e + 1) := by
    have h := S_mul_pred p e (by omega)
    have hX : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : S p e * (p - 1) + 1 = p ^ (e + 1) := by omega
    have hc : ((S p e * (p - 1) + 1 : ℕ) : ℚ) = ((p ^ (e + 1) : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast at hc
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hc
    exact hc
  have hlt : (S p e : ℚ) * ((p : ℚ) - 1) < (p : ℚ) ^ (e + 1) := by linarith
  have hstep1 : (S p e : ℚ) < (p : ℚ) ^ (e + 1) / ((p : ℚ) - 1) := by
    rw [lt_div_iff₀ hpm1]
    exact hlt
  have hstep2 : (p : ℚ) ^ (e + 1) / ((p : ℚ) - 1) = ((p : ℚ) / ((p : ℚ) - 1)) * (p : ℚ) ^ e := by
    rw [pow_succ]
    field_simp
  have hstep3 : (p : ℚ) / ((p : ℚ) - 1) ≤ 11 / 10 := by
    rw [div_le_div_iff₀ hpm1 (by norm_num : (0 : ℚ) < 10)]
    have : (11 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpe : (0 : ℚ) ≤ (p : ℚ) ^ e := by positivity
  calc (S p e : ℚ) < (p : ℚ) ^ (e + 1) / ((p : ℚ) - 1) := hstep1
    _ = ((p : ℚ) / ((p : ℚ) - 1)) * (p : ℚ) ^ e := hstep2
    _ ≤ (11 / 10) * (p : ℚ) ^ e := mul_le_mul_of_nonneg_right hstep3 hpe

/-- **Lemma B, closed form**: with `S p e < (11 / 10) * p ^ e` on the
exact block, the cap becomes
`q ^ (e q) < 100 * J.card * (11 / 10) ^ (t \ J).card
  * (∏ p ∈ t \ J, p ^ (e p)) * (∏ p ∈ J, p)` in ℚ. -/
theorem lemmaB' {t J : Finset ℕ} (hJ : J ⊆ t) (hJne : J.Nonempty)
    (hp11 : ∀ p ∈ t, 11 ≤ p) (e : ℕ → ℕ)
    (hprod : ∏ p ∈ t, R p (e p) = 100 / 91) :
    ∃ q ∈ J, (q : ℚ) ^ (e q) < 100 * (J.card : ℚ) * (11 / 10) ^ (t \ J).card
      * (∏ p ∈ t \ J, (p : ℚ) ^ (e p)) * (∏ p ∈ J, (p : ℚ)) := by
  obtain ⟨q, hq, hqcap⟩ := lemmaB hJ hJne hp11 e hprod
  refine ⟨q, hq, ?_⟩
  have hSprod : ((∏ p ∈ t \ J, S p (e p) : ℕ) : ℚ)
      ≤ (11 / 10) ^ (t \ J).card * ∏ p ∈ t \ J, (p : ℚ) ^ (e p) := by
    rw [Nat.cast_prod]
    calc ∏ p ∈ t \ J, (S p (e p) : ℚ)
        ≤ ∏ p ∈ t \ J, ((11 / 10) * (p : ℚ) ^ (e p)) :=
          Finset.prod_le_prod
            (fun p _ => by exact_mod_cast Nat.zero_le (S p (e p)))
            (fun p hp => (S_lt (hp11 p (Finset.mem_sdiff.mp hp).1)).le)
      _ = (11 / 10) ^ (t \ J).card * ∏ p ∈ t \ J, (p : ℚ) ^ (e p) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hprodpos : (0 : ℚ) ≤ ((∏ p ∈ J, p : ℕ) : ℚ) := by
    exact_mod_cast Nat.zero_le _
  have hmul : ((∏ p ∈ t \ J, S p (e p) : ℕ) : ℚ) * ((∏ p ∈ J, p : ℕ) : ℚ)
      ≤ ((11 / 10) ^ (t \ J).card * ∏ p ∈ t \ J, (p : ℚ) ^ (e p))
        * ((∏ p ∈ J, p : ℕ) : ℚ) :=
    mul_le_mul_of_nonneg_right hSprod hprodpos
  have hqcast : ((q ^ (e q) : ℕ) : ℚ)
      < ((100 * J.card * ((∏ p ∈ t \ J, S p (e p)) * (∏ p ∈ J, p)) : ℕ) : ℚ) := by
    exact_mod_cast hqcap
  push_cast at hqcast
  push_cast at hmul
  have h100 : (0 : ℚ) ≤ 100 * (J.card : ℚ) := by positivity
  have hstep : 100 * (J.card : ℚ)
        * ((∏ p ∈ t \ J, (S p (e p) : ℚ)) * (∏ p ∈ J, (p : ℚ)))
      ≤ 100 * (J.card : ℚ)
        * (((11 / 10) ^ (t \ J).card * ∏ p ∈ t \ J, (p : ℚ) ^ (e p))
          * (∏ p ∈ J, (p : ℚ))) :=
    mul_le_mul_of_nonneg_left hmul h100
  push_cast
  linarith [hqcast, hstep]

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
