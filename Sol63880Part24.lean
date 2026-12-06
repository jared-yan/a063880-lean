/-
Part 24: the hook criterion. If `ℓ ∣ U q e = 1 + q ^ e` with `ℓ` an
odd prime, then `v₂(e) < v₂(ℓ - 1)`. The group-theoretic core: the
unit `q` in `ZMod ℓ` has order dividing `2 * e` but not `e`, hence
its 2-adic valuation is exactly `v₂(e) + 1`, and the order divides
`ℓ - 1`. The pure 2-adic step is `factorization_two_eq_of_dvd_two_mul`.
Unifies the ℓ = 7 and ℓ = 13 case tables of Parts 11-12: for
`ℓ ≡ 3 (mod 4)` it forces `e` odd. Imports the frozen, verified
`Sol63880Part23`.
-/
import Sol63880Part23

open OeisA63880

namespace Muse

/-- Pure 2-adic step: if `d ∣ 2 * e` but `d ∤ e`, the 2-adic valuation
of `d` is exactly one more than that of `e`. The odd part of `d`
already divides `e`, so the failure of `d ∣ e` must come from the
2-part. -/
theorem factorization_two_eq_of_dvd_two_mul {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (h2e : d ∣ 2 * e) (hde : ¬ d ∣ e) :
    d.factorization 2 = e.factorization 2 + 1 := by
  have h2e0 : 2 * e ≠ 0 := mul_ne_zero (by norm_num) he
  -- The 2-part of `2 * e`.
  have h2part : (2 * e).factorization 2 = e.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) he]
    simp only [Finsupp.add_apply]
    have h22 : (2 : ℕ).factorization 2 = 1 := by
      rw [Nat.prime_two.factorization]
      exact Finsupp.single_eq_same
    rw [h22]
    omega
  -- Upper bound: `2 ^ d.factorization 2 ∣ d ∣ 2 * e`.
  have hup : d.factorization 2 ≤ e.factorization 2 + 1 := by
    have h1 : 2 ^ d.factorization 2 ∣ 2 * e :=
      dvd_trans (Nat.ordProj_dvd d 2) h2e
    have h3 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2e0).mp h1
    omega
  -- Lower bound: if `d.factorization 2 ≤ e.factorization 2` then `d ∣ e`.
  have hlow : e.factorization 2 < d.factorization 2 := by
    by_contra hcon
    push_neg at hcon
    apply hde
    rw [← Nat.factorization_le_iff_dvd hd he, Finsupp.le_iff]
    intro i hi
    rw [Nat.support_factorization] at hi
    obtain ⟨hiprime, hidvd, -⟩ := Nat.mem_primeFactors.mp hi
    by_cases hi2 : i = 2
    · rw [hi2]
      exact hcon
    · -- `i ^ d.factorization i ∣ d ∣ 2 * e`, and `i` is coprime to `2`.
      have hpow : i ^ d.factorization i ∣ 2 * e :=
        dvd_trans (Nat.ordProj_dvd d i) h2e
      have hcop : Nat.Coprime (i ^ d.factorization i) 2 := by
        by_cases hf0 : d.factorization i = 0
        · rw [hf0]
          simp
        · have hfpos : 0 < d.factorization i := Nat.pos_of_ne_zero hf0
          rw [Nat.coprime_pow_left_iff hfpos]
          have h2ndvd : ¬ 2 ∣ i := by
            intro h
            rcases (Nat.dvd_prime hiprime).mp h with h1 | h1
            · norm_num at h1
            · exact hi2 h1.symm
          exact ((Nat.prime_two.coprime_iff_not_dvd).mpr h2ndvd).symm
      have hdvd2 : i ^ d.factorization i ∣ e := hcop.dvd_of_dvd_mul_left hpow
      exact (Nat.Prime.pow_dvd_iff_le_factorization hiprime he).mp hdvd2
  omega

/-- Hook criterion: if `ℓ ∣ 1 + q ^ e` with `ℓ` an odd prime, then
`v₂(e) < v₂(ℓ - 1)`. -/
theorem hook_criterion {ℓ q e : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hU : ℓ ∣ U q e) :
    padicValNat 2 e < padicValNat 2 (ℓ - 1) := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have hℓ1 : ℓ - 1 ≠ 0 := by
    have h2 := hℓ.two_le
    omega
  -- `e ≠ 0`: otherwise `U q 0 = 2` and `ℓ ∣ 2`.
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hU
    have hU2 : U q 0 = 2 := by simp [U]
    rw [hU2] at hU
    rcases (Nat.dvd_prime Nat.prime_two).mp hU with h1 | h1
    · exact hℓ.ne_one h1
    · exact hℓ2 h1
  -- `ℓ ∤ q`: otherwise `ℓ ∣ q ^ e` and `ℓ ∣ 1`.
  have hℓnq : ¬ ℓ ∣ q := by
    intro hq
    have hqe : ℓ ∣ q ^ e := dvd_trans hq (dvd_pow_self q he0)
    have h1 : ℓ ∣ 1 + q ^ e - q ^ e := Nat.dvd_sub hU hqe
    rw [Nat.add_sub_cancel] at h1
    exact hℓ.ne_one (Nat.dvd_one.mp h1)
  have hcop : Nat.Coprime q ℓ :=
    Nat.Coprime.symm ((hℓ.coprime_iff_not_dvd).mpr hℓnq)
  haveI : NeZero ℓ := ⟨hℓ0⟩
  set u : (ZMod ℓ)ˣ := ZMod.unitOfCoprime q hcop with hu
  have hcoe : (u : ZMod ℓ) = (q : ZMod ℓ) := ZMod.coe_unitOfCoprime q hcop
  -- `(q : ZMod ℓ) ^ e = -1`.
  have hqe : (q : ZMod ℓ) ^ e = -1 := by
    have hcast : ((1 + q ^ e : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hU
    have h1 : (1 : ZMod ℓ) + (q : ZMod ℓ) ^ e = 0 := by
      have h2 := hcast
      push_cast at h2
      exact h2
    exact eq_neg_of_add_eq_zero_right h1
  -- `u ^ (2 * e) = 1`.
  have h2e : u ^ (2 * e) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    rw [hcoe, mul_comm 2 e, pow_mul, hqe, pow_two, neg_mul_neg, one_mul]
  -- `u ^ e ≠ 1`: otherwise `-1 = 1` in `ZMod ℓ` and `ℓ ∣ 2`.
  have hne1 : u ^ e ≠ 1 := by
    intro h
    have h3 : (q : ZMod ℓ) ^ e = 1 := by
      have h4 := congrArg (fun v : (ZMod ℓ)ˣ => (v : ZMod ℓ)) h
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at h4
      rw [hcoe] at h4
      exact h4
    rw [hqe] at h3
    have h20 : (2 : ZMod ℓ) = 0 := by
      have h4 : (-1 : ZMod ℓ) + 1 = 1 + 1 := congrArg (· + 1) h3
      rw [neg_add_cancel] at h4
      rw [← one_add_one_eq_two]
      exact h4.symm
    have hdvd : ℓ ∣ 2 := by
      have h5 : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h20
      exact (ZMod.natCast_eq_zero_iff 2 ℓ).mp h5
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
    · exact hℓ.ne_one h1
    · exact hℓ2 h1
  -- `orderOf u` divides `2 * e` but not `e`.
  have hd2e : orderOf u ∣ 2 * e := orderOf_dvd_iff_pow_eq_one.mpr h2e
  have hdne : ¬ orderOf u ∣ e := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hd0 : orderOf u ≠ 0 := (orderOf_pos u).ne'
  -- `orderOf u ∣ ℓ - 1`.
  have hdvd : orderOf u ∣ ℓ - 1 := by
    have hcard : orderOf u ∣ Fintype.card (ZMod ℓ)ˣ := orderOf_dvd_card
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hℓ] at hcard
  -- The pure 2-adic step plus monotonicity.
  have hval : (orderOf u).factorization 2 = e.factorization 2 + 1 :=
    factorization_two_eq_of_dvd_two_mul hd0 he0 hd2e hdne
  have hle : (orderOf u).factorization 2 ≤ (ℓ - 1).factorization 2 := by
    have h1 : 2 ^ (orderOf u).factorization 2 ∣ ℓ - 1 :=
      dvd_trans (Nat.ordProj_dvd _ _) hdvd
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hℓ1).mp h1
  have hfin : e.factorization 2 < (ℓ - 1).factorization 2 := by omega
  rwa [Nat.factorization_def e Nat.prime_two,
    Nat.factorization_def (ℓ - 1) Nat.prime_two] at hfin

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
