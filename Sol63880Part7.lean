/-
Part 7: Eq3 local layer — exact 3-adic values of `S` and `U`.
Imports the frozen, verified `Sol63880Part6`.
-/
import Sol63880Part6

open OeisA63880

namespace Muse

open scoped ArithmeticFunction.sigma

/-- Successor step for `S`. -/
theorem S_succ (p e : ℕ) : S p (e + 1) = S p e + p ^ (e + 1) :=
  Finset.sum_range_succ _ _

/-- Powers of a number `≡ 2 (mod 3)` alternate `1, 2` modulo `3`. -/
theorem pow_mod_three_of_eq_two {q : ℕ} (hq : q % 3 = 2) (i : ℕ) :
    (q ^ i) % 3 = if i % 2 = 0 then 1 else 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]
    by_cases hi : i % 2 = 0
    · rw [if_pos hi, if_neg (by omega : ¬ (i + 1) % 2 = 0)]
    · rw [if_neg hi, if_pos (by omega : (i + 1) % 2 = 0)]

/-- `S 3 b ≡ 1 (mod 3)`, so its 3-adic valuation is `0`. -/
theorem padicValNat_three_S_three (b : ℕ) : padicValNat 3 (S 3 b) = 0 := by
  have key : ∀ b, (S 3 b) % 3 = 1 := by
    intro b
    induction b with
    | zero => show (∑ i ∈ Finset.range 1, (3 : ℕ) ^ i) % 3 = 1; simp
    | succ b ih =>
      rw [S_succ]
      have h0 : (3 ^ (b + 1)) % 3 = 0 := by
        rw [pow_succ]; exact Nat.mul_mod_left _ _
      omega
  exact padicValNat.eq_zero_of_not_dvd (by have h := key b; omega)

/-- `U 3 b = 1 + 3^b ≡ 1 (mod 3)` (or `2` at `b = 0`), so its valuation is `0`. -/
theorem padicValNat_three_U_three (b : ℕ) : padicValNat 3 (U 3 b) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (3 ∣ 1 + 3 ^ b)
  rcases b with _ | b
  · norm_num
  · have h0 : (3 ^ (b + 1)) % 3 = 0 := by
      rw [pow_succ]; exact Nat.mul_mod_left _ _
    omega

/-- For `q ≡ 1 (mod 3)`, `U q e ≡ 2 (mod 3)`, so its valuation is `0`. -/
theorem padicValNat_three_U_of_mod_one {q : ℕ} (hq : q % 3 = 1) (e : ℕ) :
    padicValNat 3 (U q e) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (3 ∣ 1 + q ^ e)
  have hp : (q ^ e) % 3 = 1 := by rw [Nat.pow_mod, hq, one_pow]; norm_num
  omega

/-- For `q ≡ 1 (mod 3)`: `v₃(S q e) = v₃(e + 1)` (LTE). -/
theorem padicValNat_three_S_of_mod_one {q : ℕ} (hq : q.Prime) (h1 : q % 3 = 1) (e : ℕ) :
    padicValNat 3 (S q e) = padicValNat 3 (e + 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hqe : q ^ (e + 1) - 1 = S q e * (q - 1) := (S_mul_pred q e hq.one_lt.le).symm
  have hS0 : S q e ≠ 0 := (S_pos q e).ne'
  have hqm1 : q - 1 ≠ 0 := by have h := hq.one_lt; omega
  have hmul : padicValNat 3 (q ^ (e + 1) - 1)
      = padicValNat 3 (S q e) + padicValNat 3 (q - 1) := by
    rw [hqe, padicValNat.mul hS0 hqm1]
  have hxy : 3 ∣ q - 1 := by omega
  have hx : ¬ 3 ∣ q := by omega
  have hn : e + 1 ≠ 0 := by omega
  have hLTE : padicValNat 3 (q ^ (e + 1) - 1 ^ (e + 1))
      = padicValNat 3 (q - 1) + padicValNat 3 (e + 1) :=
    padicValNat.pow_sub_pow (p := 3) (x := q) (y := 1) (by norm_num) hq.one_lt hxy hx hn
  rw [one_pow] at hLTE
  omega

/-- For `q ≡ 2 (mod 3)` and even `e`, `U q e ≡ 2 (mod 3)`, valuation `0`. -/
theorem padicValNat_three_U_of_mod_two_even {q : ℕ} (hq : q % 3 = 2) {e : ℕ}
    (he : e % 2 = 0) : padicValNat 3 (U q e) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (3 ∣ 1 + q ^ e)
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr he
  have hp : (q ^ e) % 3 = 1 := by
    rw [hk, show k + k = 2 * k from by ring, pow_mul]
    rw [Nat.pow_mod]
    have h2 : (q ^ 2) % 3 = 1 := by rw [Nat.pow_mod, hq]
    rw [h2, one_pow]; norm_num
  omega

/-- For `q ≡ 2 (mod 3)` and odd `e`: `v₃(U q e) = v₃(q + 1) + v₃(e)` (LTE). -/
theorem padicValNat_three_U_of_mod_two_odd {q : ℕ} (hq : q % 3 = 2) {e : ℕ}
    (he : e % 2 = 1) : padicValNat 3 (U q e) = padicValNat 3 (q + 1) + padicValNat 3 e := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hxy : 3 ∣ q + 1 := by omega
  have hx : ¬ 3 ∣ q := by omega
  have h := padicValNat.pow_add_pow (p := 3) (x := q) (y := 1) (by norm_num) hxy hx
    (Nat.odd_iff.mpr he)
  rw [one_pow] at h
  show padicValNat 3 (1 + q ^ e) = _
  rw [add_comm]
  exact h

/-- For `q ≡ 2 (mod 3)` and even `e`, `S q e ≡ 1 (mod 3)`, valuation `0`. -/
theorem padicValNat_three_S_of_mod_two_even {q : ℕ} (hq : q % 3 = 2) {e : ℕ}
    (he : e % 2 = 0) : padicValNat 3 (S q e) = 0 := by
  have key : ∀ k, (S q (2 * k)) % 3 = 1 := by
    intro k
    induction k with
    | zero => show (∑ i ∈ Finset.range 1, q ^ i) % 3 = 1; simp
    | succ k ih =>
      have h1 : S q (2 * (k + 1)) = S q (2 * k) + q ^ (2 * k + 1) + q ^ (2 * k + 2) := by
        have e1 := S_succ q (2 * k + 1)
        have e2 := S_succ q (2 * k)
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 from by ring, e1, e2,
          show 2 * k + 1 + 1 = 2 * k + 2 from by ring]
      rw [h1]
      have hp1 := pow_mod_three_of_eq_two hq (2 * k + 1)
      have hp2 := pow_mod_three_of_eq_two hq (2 * k + 2)
      rw [if_neg (by omega : ¬ (2 * k + 1) % 2 = 0)] at hp1
      rw [if_pos (by omega : (2 * k + 2) % 2 = 0)] at hp2
      omega
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr he
  exact padicValNat.eq_zero_of_not_dvd (by
    have h := key k
    rw [hk, show k + k = 2 * k from by ring]
    omega)

/-- For `q ≡ 2 (mod 3)` and odd `e`: `v₃(S q e) = v₃(q + 1) + v₃((e + 1) / 2)` (LTE). -/
theorem padicValNat_three_S_of_mod_two_odd {q : ℕ} (hq : q.Prime) (h2 : q % 3 = 2) {e : ℕ}
    (he : e % 2 = 1) :
    padicValNat 3 (S q e) = padicValNat 3 (q + 1) + padicValNat 3 ((e + 1) / 2) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set m := (e + 1) / 2 with hm
  have hm2 : 2 * m = e + 1 := by omega
  have hm0 : m ≠ 0 := by omega
  have hq2mod : (q ^ 2) % 3 = 1 := by rw [Nat.pow_mod, h2]
  have hfact : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have h : (q - 1) * (q + 1) + 1 = q ^ 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      simp [pow_two]; ring
    omega
  have hv1 : padicValNat 3 (q ^ 2 - 1) = padicValNat 3 (q + 1) := by
    rw [hfact, padicValNat.mul (by have h := hq.one_lt; omega) (by positivity)]
    have hz : padicValNat 3 (q - 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (by omega)
    rw [hz, zero_add]
  have hxy : 3 ∣ q ^ 2 - 1 := by omega
  have hx : ¬ 3 ∣ q ^ 2 := by omega
  have hLTE : padicValNat 3 ((q ^ 2) ^ m - 1 ^ m)
      = padicValNat 3 (q ^ 2 - 1) + padicValNat 3 m :=
    padicValNat.pow_sub_pow (p := 3) (x := q ^ 2) (y := 1) (by norm_num)
      (by nlinarith [hq.one_lt]) hxy hx hm0
  rw [one_pow] at hLTE
  have hpow : q ^ (e + 1) = (q ^ 2) ^ m := by rw [← hm2, pow_mul]
  have hqe : q ^ (e + 1) - 1 = S q e * (q - 1) := (S_mul_pred q e hq.one_lt.le).symm
  have hmul : padicValNat 3 (q ^ (e + 1) - 1)
      = padicValNat 3 (S q e) + padicValNat 3 (q - 1) := by
    rw [hqe, padicValNat.mul (S_pos q e).ne' (by have h := hq.one_lt; omega)]
  have hz : padicValNat 3 (q - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [hpow] at hmul
  omega

/-- `v₃(S 2 a) = 0` for even `a`. -/
theorem padicValNat_three_S_two_even {a : ℕ} (ha : a % 2 = 0) :
    padicValNat 3 (S 2 a) = 0 := by
  have hS : S 2 a = 2 ^ (a + 1) - 1 := by
    have h := S_mul_pred 2 a (by norm_num)
    simpa using h
  refine padicValNat.eq_zero_of_not_dvd ?_
  have hp := pow_mod_three_of_eq_two (q := 2) (by norm_num) (a + 1)
  rw [if_neg (by omega : ¬ (a + 1) % 2 = 0)] at hp
  have hpos : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- `v₃(S 2 a) = 1 + v₃((a + 1) / 2)` for odd `a` (LTE). -/
theorem padicValNat_three_S_two_odd {a : ℕ} (ha : a % 2 = 1) :
    padicValNat 3 (S 2 a) = 1 + padicValNat 3 ((a + 1) / 2) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set m := (a + 1) / 2 with hm
  have hm2 : 2 * m = a + 1 := by omega
  have hm0 : m ≠ 0 := by omega
  have hS : S 2 a = 2 ^ (a + 1) - 1 := by
    have h := S_mul_pred 2 a (by norm_num)
    simpa using h
  have hLTE : padicValNat 3 ((2 ^ 2) ^ m - 1 ^ m)
      = padicValNat 3 (2 ^ 2 - 1) + padicValNat 3 m :=
    padicValNat.pow_sub_pow (p := 3) (x := 2 ^ 2) (y := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hm0
  rw [one_pow] at hLTE
  have hval : padicValNat 3 (2 ^ 2 - 1) = 1 := padicValNat_self
  have hpow : (2 : ℕ) ^ (a + 1) = (2 ^ 2) ^ m := by rw [← hm2, pow_mul]
  rw [hS, hpow, hLTE, hval]

/-- `v₃(U 2 a) = 0` for even `a`. -/
theorem padicValNat_three_U_two_even {a : ℕ} (ha : a % 2 = 0) :
    padicValNat 3 (U 2 a) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (3 ∣ 1 + 2 ^ a)
  have hp := pow_mod_three_of_eq_two (q := 2) (by norm_num) a
  rw [if_pos ha] at hp
  omega

/-- `v₃(U 2 a) = 1 + v₃(a)` for odd `a` (LTE). -/
theorem padicValNat_three_U_two_odd {a : ℕ} (ha : a % 2 = 1) :
    padicValNat 3 (U 2 a) = 1 + padicValNat 3 a := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by norm_num)
    (by norm_num) (by norm_num) (Nat.odd_iff.mpr ha)
  rw [one_pow] at h
  have hself : padicValNat 3 (2 + 1) = 1 := padicValNat_self
  rw [hself] at h
  show padicValNat 3 (1 + 2 ^ a) = _
  rw [add_comm]
  exact h

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
