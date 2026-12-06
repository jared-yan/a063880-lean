/-
Part 29: the first two links of the milestone × hook chain.
If a prime `ℓ` divides `p ^ 2 + 1`, then `(p : ZMod ℓ) ^ 2 = -1`;
for an exponent `e ≡ 3 (mod 4)` this gives `ℓ ∣ S p e` whenever
`ℓ ∤ p - 1`, and the unit `p` has exact order `4` in
`(ZMod ℓ)ˣ`, so `4 ∣ ℓ - 1`. Imports the frozen, verified
`Sol63880Part28`.
-/
import Sol63880Part28

open OeisA63880

namespace Muse

/-- If `ℓ ∣ p ^ 2 + 1` then `p ^ 2 = -1` in `ZMod ℓ`. -/
theorem sq_eq_neg_one_zmod {p ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ∣ p ^ 2 + 1) : (p : ZMod ℓ) ^ 2 = -1 := by
  haveI : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  have hcast : ((p ^ 2 + 1 : ℕ) : ZMod ℓ) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hℓp
  push_cast at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- In `ZMod ℓ` with `ℓ` an odd prime, `-1 ≠ 1`. -/
theorem neg_one_ne_one_zmod {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    (-1 : ZMod ℓ) ≠ 1 := by
  haveI : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  intro hcon
  have h' : (2 : ZMod ℓ) = 0 := by
    calc (2 : ZMod ℓ) = 1 + 1 := by ring
      _ = -1 + 1 := by rw [hcon]
      _ = 0 := neg_add_cancel 1
  have h2z : ((2 : ℕ) : ZMod ℓ) = 0 := by
    rw [Nat.cast_ofNat]
    exact h'
  have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2z
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · exact hℓ.ne_one h
  · exact hℓ2 h

/-- First chain link: if `ℓ ∣ p ^ 2 + 1` is prime, `e ≡ 3
(mod 4)`, and `ℓ ∤ p - 1`, then `ℓ ∣ S p e`. -/
theorem dvd_S_of_dvd_sq_add_one {p ℓ e : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ∣ p ^ 2 + 1) (he : e % 4 = 3) (hp : 1 ≤ p)
    (hcop : ¬ ℓ ∣ p - 1) : ℓ ∣ S p e := by
  haveI : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  have hp2 := sq_eq_neg_one_zmod hℓ hℓp
  have hpe : (p : ZMod ℓ) ^ (e + 1) = 1 := by
    have hm2 : e + 1 = 2 * (2 * ((e + 1) / 4)) := by omega
    conv_lhs => rw [hm2, pow_mul, hp2, pow_mul]
    simp [neg_one_sq]
  have hdvd1 : ℓ ∣ p ^ (e + 1) - 1 := by
    have hcast : ((p ^ (e + 1) - 1 : ℕ) : ZMod ℓ) = 0 := by
      have hge : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one, hpe, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hS := S_mul_pred p e hp
  rw [← hS] at hdvd1
  rcases (Nat.Prime.dvd_mul hℓ).mp hdvd1 with h | h
  · exact h
  · exact absurd h hcop

/-- Second chain link: a prime `ℓ ∣ p ^ 2 + 1`, `ℓ ≠ 2`, with
`ℓ ∤ p` and `ℓ ∤ p - 1`, satisfies `4 ∣ ℓ - 1` (the unit `p`
has exact order `4` in `(ZMod ℓ)ˣ`). -/
theorem four_dvd_sub_one_of_dvd_sq_add_one {p ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ∣ p ^ 2 + 1) (hℓ2 : ℓ ≠ 2) (hp0 : ¬ ℓ ∣ p)
    (hcop : ¬ ℓ ∣ p - 1) : 4 ∣ ℓ - 1 := by
  haveI : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  have hp1 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      rw [h] at hℓp
      exact hℓ.ne_one (Nat.dvd_one.mp (by simpa using hℓp))
    · exact h
  have hp2 := sq_eq_neg_one_zmod hℓ hℓp
  have hcop' : Nat.Coprime p ℓ :=
    (hℓ.coprime_iff_not_dvd.mpr hp0).symm
  have hcoe : ∀ k : ℕ,
      ((ZMod.unitOfCoprime p hcop' ^ k : (ZMod ℓ)ˣ) : ZMod ℓ)
        = (p : ZMod ℓ) ^ k := by
    intro k
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  have hu2 : ZMod.unitOfCoprime p hcop' ^ 2 ≠ 1 := by
    intro hcon
    have h1 : (p : ZMod ℓ) ^ 2 = 1 := by
      have h := congrArg (fun v : (ZMod ℓ)ˣ => (v : ZMod ℓ)) hcon
      rw [hcoe 2, Units.val_one] at h
      exact h
    exact neg_one_ne_one_zmod hℓ hℓ2 (hp2.symm.trans h1)
  have hu1 : ZMod.unitOfCoprime p hcop' ≠ 1 := by
    intro hcon
    have h1 : (p : ZMod ℓ) = 1 := by
      have h := congrArg (fun v : (ZMod ℓ)ˣ => (v : ZMod ℓ)) hcon
      rwa [ZMod.coe_unitOfCoprime, Units.val_one] at h
    have hdvd : ℓ ∣ p - 1 := by
      have hcast : ((p - 1 : ℕ) : ZMod ℓ) = 0 := by
        rw [Nat.cast_sub hp1, h1, Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    exact hcop hdvd
  have h4 : orderOf (ZMod.unitOfCoprime p hcop') ∣ 4 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    rw [hcoe 4, Units.val_one]
    have h4' : (4 : ℕ) = 2 * 2 := rfl
    rw [h4', pow_mul, hp2]
    exact neg_one_sq
  have hord : orderOf (ZMod.unitOfCoprime p hcop') = 4 := by
    have h4' : orderOf (ZMod.unitOfCoprime p hcop') ∣ 2 ^ 2 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact h4
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp h4'
      with ⟨k, hk, hkeq⟩
    interval_cases k
    · exact absurd (orderOf_eq_one_iff.mp (by simpa using hkeq)) hu1
    · have h := pow_orderOf_eq_one (ZMod.unitOfCoprime p hcop')
      rw [hkeq] at h
      norm_num at h
      exact absurd h hu2
    · simpa using hkeq
  have hdvd : orderOf (ZMod.unitOfCoprime p hcop') ∣ ℓ - 1 := by
    have h : orderOf (ZMod.unitOfCoprime p hcop')
        ∣ Fintype.card (ZMod ℓ)ˣ := orderOf_dvd_card
    have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
    rwa [hcard] at h
  rwa [hord] at hdvd

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
