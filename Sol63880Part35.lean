/-
Sol63880Part35.lean — the boundary lemma for all ω (Claude, round 4,
2026-12-05; proof and numeric cases verified by Muse the same day).

For any nonempty finite set `t` of primes ≥ 11, with `m = ∏ p ∈ t, p`
(squarefree), `91 * m ≠ 100 * ∏ p ∈ t, (p - 1)` — i.e. `91m ≠ 100φ(m)`.
Proof: the largest prime `P ∈ t` divides `91m`, but `P ∤ 100` and
`P ∤ p - 1` for every `p ∈ t` (as `0 < p - 1 < P`), so `P ∤ 100φ(m)`.
This is exactly the statement that the Lemma A gap numerator
`91∏p - 100∏(p-1)` is nonzero, for every ω at once; it subsumes the
ω = 2, 3 boundary-equality exclusions (`C_pC_q = T` has no prime
solutions is the |t| = 2 case in ℚ form, `prod_C_ne` below).

Solver of record: Muse.
-/

import Sol63880Part34

namespace Muse

/-- The boundary lemma (ℕ form): `91 * ∏ p ≠ 100 * ∏ (p - 1)` for any
nonempty finset of primes ≥ 11. -/
theorem boundary_ne {t : Finset ℕ} (ht : t.Nonempty)
    (hp : ∀ p ∈ t, Nat.Prime p) (h11 : ∀ p ∈ t, 11 ≤ p) :
    91 * ∏ p ∈ t, p ≠ 100 * ∏ p ∈ t, (p - 1) := by
  intro hEq
  set P := t.max' ht with hP
  have hPmem : P ∈ t := Finset.max'_mem t ht
  have hPp : Nat.Prime P := hp P hPmem
  have hP11 : 11 ≤ P := h11 P hPmem
  have hPdvd : P ∣ 100 * ∏ p ∈ t, (p - 1) := by
    have h1 : P ∣ 91 * ∏ p ∈ t, p :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hPmem) 91
    rw [hEq] at h1
    exact h1
  rcases (Nat.Prime.dvd_mul hPp).mp hPdvd with h100 | hprod
  · -- P ∣ 100, but P ≥ 11 is prime, so P ∈ {2, 5}: contradiction.
    have h10 : P ∣ 10 := by
      have hsq : P ∣ 10 ^ 2 := by norm_num at h100 ⊢; exact h100
      exact hPp.dvd_of_dvd_pow hsq
    have h10' : P ∣ 2 * 5 := h10
    rcases (Nat.Prime.dvd_mul hPp).mp h10' with h2 | h5
    · have : P = 2 := (Nat.prime_dvd_prime_iff_eq hPp (by norm_num)).mp h2
      omega
    · have : P = 5 := (Nat.prime_dvd_prime_iff_eq hPp (by norm_num)).mp h5
      omega
  · -- P ∣ ∏ (p - 1), so P ∣ p - 1 for some p ∈ t, but 0 < p - 1 < P.
    have hPrime : Prime P := hPp.prime
    rw [Prime.dvd_finsetProd_iff hPrime (fun p => p - 1)] at hprod
    obtain ⟨p, hpmem, hpdvd⟩ := hprod
    have hple : p ≤ P := Finset.le_max' t p hpmem
    have hp11 : 11 ≤ p := h11 p hpmem
    have hlt : p - 1 < P := by omega
    have hpos : 0 < p - 1 := by omega
    have hle : P ≤ p - 1 := Nat.le_of_dvd hpos hpdvd
    omega

/-- The boundary lemma (ℚ form): the ceiling product `∏ p/(p-1)` never
equals `100/91`, for any nonempty finset of primes ≥ 11. -/
theorem prod_C_ne {t : Finset ℕ} (ht : t.Nonempty)
    (hp : ∀ p ∈ t, Nat.Prime p) (h11 : ∀ p ∈ t, 11 ≤ p) :
    ∏ p ∈ t, ((p : ℚ) / (p - 1)) ≠ 100 / 91 := by
  intro h
  apply boundary_ne ht hp h11
  rw [Finset.prod_div_distrib] at h
  have hcast1 : ∏ p ∈ t, ((p : ℚ) - 1)
      = ((∏ p ∈ t, (p - 1 : ℕ) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hpmem
    have hp1 : 1 ≤ p := by
      have := hp p hpmem
      exact this.one_le
    rw [Nat.cast_sub hp1]
    norm_num
  have hcast2 : ∏ p ∈ t, (p : ℚ) = ((∏ p ∈ t, p : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
  rw [hcast1, hcast2] at h
  have hBpos : (0 : ℚ) < ((∏ p ∈ t, (p - 1 : ℕ) : ℕ) : ℚ) := by
    have h1 : 0 < ∏ p ∈ t, (p - 1 : ℕ) := by
      apply Finset.prod_pos
      intro p hpmem
      have := h11 p hpmem
      omega
    exact_mod_cast h1
  rw [div_eq_iff (ne_of_gt hBpos)] at h
  have hN : 91 * ∏ p ∈ t, p = 100 * ∏ p ∈ t, (p - 1 : ℕ) := by
    have h' : ((∏ p ∈ t, p : ℕ) : ℚ) * 91
        = 100 * ((∏ p ∈ t, (p - 1 : ℕ) : ℕ) : ℚ) := by
      have := h
      field_simp at this ⊢
      linarith [this]
    have h'' : (∏ p ∈ t, p) * 91 = 100 * ∏ p ∈ t, (p - 1) := by
      exact_mod_cast h'
    omega
  exact hN

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
