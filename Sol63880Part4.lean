/-
Part 4 (draft): exact local 2-adic values (the LTE layer) for A063880.
Imports the frozen, verified `Sol63880Part3`.
-/
import Sol63880Part3
import Mathlib.NumberTheory.Multiplicity

open OeisA63880

namespace Muse

open scoped ArithmeticFunction.sigma

/-- Geometric key identity: `S q e * (q - 1) = q ^ (e + 1) - 1` in `ℕ`. -/
theorem S_mul_pred (q e : ℕ) (hq : 1 ≤ q) : S q e * (q - 1) = q ^ (e + 1) - 1 := by
  have hZ : (S q e : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ (e + 1) - 1 := by
    have hcast : (S q e : ℤ) = ∑ i ∈ Finset.range (e + 1), (q : ℤ) ^ i := by
      simp [S]
    rw [hcast]
    exact geom_sum_mul (q : ℤ) (e + 1)
  have hN : S q e * (q - 1) + 1 = q ^ (e + 1) := by
    have h1 : ((S q e * (q - 1) + 1 : ℕ) : ℤ) = ((q ^ (e + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hq]
      rw [hZ]
      ring
    exact Nat.cast_inj.mp h1
  have h2 : 1 ≤ q ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- For odd `q` and even `e`, `S q e` is odd. -/
theorem padicValNat_two_S_even_exp {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : e % 2 = 0) :
    padicValNat 2 (S q e) = 0 := by
  have hodd : ∀ i, (q ^ i) % 2 = 1 := fun i => by
    have h1 : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    rw [Nat.pow_mod, h1, one_pow]; norm_num
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (2 ∣ ∑ i ∈ Finset.range (e + 1), q ^ i)
  rw [Nat.dvd_iff_mod_eq_zero, sum_range_mod_two _ hodd]
  omega

/-- For odd `q` and odd `e`: `v₂(S q e) = v₂(q + 1) + v₂(e + 1) - 1` (LTE). -/
theorem padicValNat_two_S_odd_exp {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : e % 2 = 1) :
    padicValNat 2 (S q e) = padicValNat 2 (q + 1) + padicValNat 2 (e + 1) - 1 := by
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hndvd : ¬ 2 ∣ q := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hodd
  have hqe : q ^ (e + 1) - 1 = S q e * (q - 1) := (S_mul_pred q e hq.one_lt.le).symm
  have hS0 : S q e ≠ 0 := (S_pos q e).ne'
  have hqm1 : q - 1 ≠ 0 := by have h := hq.one_lt; omega
  have hmul : padicValNat 2 (q ^ (e + 1) - 1)
      = padicValNat 2 (S q e) + padicValNat 2 (q - 1) := by
    rw [hqe, padicValNat.mul hS0 hqm1]
  have hLTE := padicValNat.pow_two_sub_one (x := q) (n := e + 1) hq.one_lt hndvd
    (by omega) ((Nat.odd_iff.mpr he).add_one)
  omega

/-- For odd `q` and even `e`, `v₂(U q e) = 1`. -/
theorem padicValNat_two_U_even_exp {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : e % 2 = 0) :
    padicValNat 2 (U q e) = 1 := by
  obtain ⟨t, ht⟩ : Even e := Nat.even_iff.mpr he
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hsq : (q ^ t) ^ 2 % 8 = 1 := by
    have h8 : 8 ∣ (q ^ t) ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hodd.pow
    obtain ⟨c, hc⟩ := h8
    have hpos : 0 < (q ^ t) ^ 2 := pow_pos (pow_pos hq.pos t) 2
    omega
  have hU : U q e = 1 + (q ^ t) ^ 2 := by
    show 1 + q ^ e = 1 + (q ^ t) ^ 2
    rw [ht, pow_add, ← pow_two]
  rw [hU]
  have hne : 1 + (q ^ t) ^ 2 ≠ 0 := by positivity
  have h2dvd : 2 ∣ 1 + (q ^ t) ^ 2 := by omega
  have h4ndvd : ¬ 4 ∣ 1 + (q ^ t) ^ 2 := by omega
  have hge : 1 ≤ padicValNat 2 (1 + (q ^ t) ^ 2) :=
    (padicValNat_dvd_iff_le hne).1 (by rwa [pow_one])
  have hlt : padicValNat 2 (1 + (q ^ t) ^ 2) < 2 := by
    by_contra h
    push Not at h
    have hdvd : (2 : ℕ) ^ 2 ∣ 1 + (q ^ t) ^ 2 := (padicValNat_dvd_iff_le hne).2 h
    exact h4ndvd hdvd
  omega

/-- For odd `q` and odd `e`: `v₂(U q e) = v₂(q + 1)` (LTE). -/
theorem padicValNat_two_U_odd_exp {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : e % 2 = 1) :
    padicValNat 2 (U q e) = padicValNat 2 (q + 1) := by
  have hodd : Odd q := hq.odd_of_ne_two hq2
  have hndvd : ¬ 2 ∣ q := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hodd
  have he0 : e ≠ 0 := by omega
  have hqm1 : q - 1 ≠ 0 := by have h := hq.one_lt; omega
  have hqe1 : q ^ e - 1 = S q (e - 1) * (q - 1) := by
    have h := S_mul_pred q (e - 1) hq.one_lt.le
    rw [show e - 1 + 1 = e from by omega] at h
    exact h.symm
  have hB1 : padicValNat 2 (S q (e - 1)) = 0 :=
    padicValNat_two_S_even_exp hq hq2 (by omega)
  have hfact : q ^ (2 * e) - 1 = (q ^ e - 1) * (q ^ e + 1) := by
    have hx : (q ^ e) ^ 2 = q ^ (2 * e) := by rw [← pow_mul, mul_comm e 2]
    have h1 : (q ^ e - 1) * (q ^ e + 1) + 1 = (q ^ e) ^ 2 := by
      have hx1 : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
      cases hqe : q ^ e with
      | zero => omega
      | succ x =>
        simp only [Nat.succ_sub_one, pow_two]
        ring
    rw [← hx]
    have h2 : 1 ≤ (q ^ e) ^ 2 := Nat.one_le_pow _ _ (pow_pos hq.pos e)
    omega
  have hqe_pos : 2 ≤ q ^ e := by
    calc (2 : ℕ) ≤ q ^ 1 := by rw [pow_one]; have h := hq.two_le; omega
      _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos (by omega)
  have hmul1 : padicValNat 2 (q ^ (2 * e) - 1)
      = padicValNat 2 (q ^ e - 1) + padicValNat 2 (q ^ e + 1) := by
    rw [hfact, padicValNat.mul (by omega) (by omega)]
  have hmul2 : padicValNat 2 (q ^ e - 1) = padicValNat 2 (q - 1) := by
    rw [hqe1, padicValNat.mul (S_pos q (e - 1)).ne' hqm1, hB1, zero_add]
  have hLTE := padicValNat.pow_two_sub_one (x := q) (n := 2 * e) hq.one_lt hndvd
    (by omega) ⟨e, by ring⟩
  have hv2e : padicValNat 2 e = 0 :=
    padicValNat.eq_zero_of_not_dvd (by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr he))
  have hv22e : padicValNat 2 (2 * e) = 1 := by
    have h : padicValNat 2 (2 * e) = padicValNat 2 2 + padicValNat 2 e :=
      padicValNat.mul two_ne_zero he0
    rw [hv2e, add_zero] at h
    rw [h]
    exact padicValNat_self
  have hU : U q e = q ^ e + 1 := by show 1 + q ^ e = q ^ e + 1; ring
  rw [hU]
  omega

/-- `S 2 a` is odd. -/
theorem padicValNat_two_S_two (a : ℕ) : padicValNat 2 (S 2 a) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (2 ∣ ∑ i ∈ Finset.range (a + 1), 2 ^ i)
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  have hdvd : ∀ i ∈ Finset.range a, 2 ∣ 2 ^ (i + 1) :=
    fun i _ => ⟨2 ^ i, by rw [pow_succ]; ring⟩
  have h2 : 2 ∣ ∑ i ∈ Finset.range a, 2 ^ (i + 1) := Finset.dvd_sum hdvd
  omega

/-- For `a ≥ 1`, `U 2 a` is odd. -/
theorem padicValNat_two_U_two {a : ℕ} (ha : 1 ≤ a) : padicValNat 2 (U 2 a) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (2 ∣ 1 + 2 ^ a)
  have hdvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  omega

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
