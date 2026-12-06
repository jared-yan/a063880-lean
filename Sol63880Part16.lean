/-
Part 16: the `5`-adic identity over the rest set in the case `v₂(n) = 2`,
`v₃(n) = 2`, and the mod-`5` classification of the prime it extracts.
Since `v₅(U 2 2) = v₅(U 3 2) = 1`, peeling `ℓ = 5` off `Eq_ℓ` gives
`∑_{rest} v₅(S) = 2 + ∑_{rest} v₅(U)`; in particular some rest prime `q` has
`5 ∣ S q e_q`, and then `q % 5` and `e_q` are tightly constrained.
Imports the frozen, verified `Sol63880Part15`.
-/
import Sol63880Part15

open OeisA63880

namespace Muse

/-- The peeled `5`-adic identity over the rest set. -/
theorem eq5_rest {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∑ p ∈ n.primeFactors \ {2, 3}, padicValNat 5 (S p (n.factorization p))
      = 2 + ∑ p ∈ n.primeFactors \ {2, 3},
          padicValNat 5 (U p (n.factorization p)) := by
  have h2mem : 2 ∈ n.primeFactors :=
    two_mem_of_factorization_pos hA.1.ne' (by omega)
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := eq_ell hA (ℓ := 5) Nat.prime_five
  have hS := sum_split_two_three (f := fun p => padicValNat 5 (S p (n.factorization p))) h2mem h3
  have hU := sum_split_two_three (f := fun p => padicValNat 5 (U p (n.factorization p))) h2mem h3
  have hv2 : padicValNat 5 2 = 0 :=
    padicValNat.eq_zero_of_not_dvd (by norm_num)
  have hS22 : padicValNat 5 (S 2 (n.factorization 2)) = 0 := by
    rw [ha]
    exact padicValNat.eq_zero_of_not_dvd (by norm_num [S, Finset.sum_range_succ])
  have hS32 : padicValNat 5 (S 3 (n.factorization 3)) = 0 := by
    rw [hb]
    exact padicValNat.eq_zero_of_not_dvd (by norm_num [S, Finset.sum_range_succ])
  have hU22 : padicValNat 5 (U 2 (n.factorization 2)) = 1 := by
    rw [ha]
    show padicValNat 5 5 = 1
    exact padicValNat_self
  have hU32 : padicValNat 5 (U 3 (n.factorization 3)) = 1 := by
    rw [hb]
    have h10 : U 3 2 = 5 * 2 := by norm_num [U]
    rw [h10, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2)]
  omega

/-- A positive `5`-adic `S`-sum over a finset yields a member divisible by `5`. -/
theorem exists_dvd_S_of_sum_pos {s : Finset ℕ} {e : ℕ → ℕ}
    (h : 1 ≤ ∑ p ∈ s, padicValNat 5 (S p (e p))) :
    ∃ p ∈ s, 5 ∣ S p (e p) := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ p ∈ s, padicValNat 5 (S p (e p)) = 0 := by
    intro p hp
    exact padicValNat.eq_zero_of_not_dvd (hcon p hp)
  rw [Finset.sum_eq_zero hzero] at h
  omega

/-- In the `a = 2`, `b = 2` case, some rest prime has `5 ∣ S`. -/
theorem exists_five_dvd_S {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ p ∈ n.primeFactors \ {2, 3}, 5 ∣ S p (n.factorization p) := by
  apply exists_dvd_S_of_sum_pos
  have h := eq5_rest hA ha h3 hb
  omega

/-- Period-`4` reduction of powers modulo `5`. -/
theorem pow_mod_five {b e : ℕ} (hb : (b ^ 4) % 5 = 1) :
    (b ^ e) % 5 = (b ^ (e % 4)) % 5 := by
  have hdecomp : b ^ e = (b ^ 4) ^ (e / 4) * b ^ (e % 4) := by
    rw [← pow_mul', ← pow_add]
    congr 1
    omega
  rw [hdecomp, Nat.mul_mod, Nat.pow_mod, hb]
  simp

/-- `S q f` modulo `5` when `q ≡ 1 (mod 5)`. -/
theorem S_mod_five_of_mod_one {q f : ℕ} (hq : q % 5 = 1) :
    (S q f) % 5 = (f + 1) % 5 := by
  have hterm : ∀ i ∈ Finset.range (f + 1), q ^ i % 5 = 1 := by
    intro i _
    rw [Nat.pow_mod, hq]
    norm_num
  have h1 : (∑ i ∈ Finset.range (f + 1), q ^ i) % 5
      = (∑ i ∈ Finset.range (f + 1), q ^ i % 5) % 5 :=
    Finset.sum_nat_mod _ _ _
  have h2 : (∑ i ∈ Finset.range (f + 1), q ^ i % 5)
      = ∑ i ∈ Finset.range (f + 1), 1 := Finset.sum_congr rfl hterm
  have h3 : (∑ i ∈ Finset.range (f + 1), (1 : ℕ)) = f + 1 := by simp
  show (∑ i ∈ Finset.range (f + 1), q ^ i) % 5 = (f + 1) % 5
  rw [h1, h2, h3]

/-- Classification: if `5 ∣ S q f` (and `1 ≤ q`), then `q % 5` and `f` are
constrained to three patterns. -/
theorem five_dvd_S_cases {q f : ℕ} (hq1 : 1 ≤ q) (h : 5 ∣ S q f) :
    (q % 5 = 1 ∧ 5 ∣ f + 1) ∨ (q % 5 = 4 ∧ f % 2 = 1)
      ∨ ((q % 5 = 2 ∨ q % 5 = 3) ∧ (f + 1) % 4 = 0) := by
  have hS0 : (S q f) % 5 = 0 := by
    obtain ⟨k, hk⟩ := h
    rw [hk]
    omega
  have hqmod : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by
    have := Nat.mod_lt q (show 0 < 5 by norm_num)
    omega
  -- From `5 ∣ S q f`, get `q ^ (f + 1) ≡ 1 (mod 5)`.
  have hpow : (q ^ (f + 1)) % 5 = 1 := by
    have hkey := S_mul_pred q f hq1
    have hY : 1 ≤ q ^ (f + 1) := Nat.one_le_pow _ _ hq1
    have hge : S q f * (q - 1) + 1 = q ^ (f + 1) := by omega
    have hdvd : 5 ∣ S q f * (q - 1) := Dvd.dvd.mul_right h _
    obtain ⟨k, hk⟩ := hdvd
    rw [← hge, hk]
    omega
  rcases hqmod with hc | hc | hc | hc | hc
  · -- `q % 5 = 0` is impossible: then `5 ∣ q ^ (f + 1)`.
    have hdvd : 5 ∣ q ^ (f + 1) :=
      dvd_trans (Nat.dvd_of_mod_eq_zero hc) (dvd_pow_self q (by omega))
    obtain ⟨k, hk⟩ := hdvd
    rw [hk] at hpow
    omega
  · -- `q % 5 = 1`: `S ≡ f + 1`.
    refine Or.inl ⟨hc, ?_⟩
    rw [S_mod_five_of_mod_one hc] at hS0
    exact Nat.dvd_of_mod_eq_zero hS0
  · -- `q % 5 = 2`
    have hb : (q ^ 4) % 5 = 1 := by
      rw [Nat.pow_mod, hc]
    rw [pow_mod_five hb] at hpow
    have hr : (f + 1) % 4 = 0 ∨ (f + 1) % 4 = 1 ∨ (f + 1) % 4 = 2
        ∨ (f + 1) % 4 = 3 := by
      have := Nat.mod_lt (f + 1) (show 0 < 4 by norm_num)
      omega
    refine Or.inr (Or.inr ⟨Or.inl hc, ?_⟩)
    rcases hr with hr | hr | hr | hr
    · exact hr
    · rw [hr, Nat.pow_mod, hc] at hpow
      norm_num at hpow
    · rw [hr, Nat.pow_mod, hc] at hpow
      norm_num at hpow
    · rw [hr, Nat.pow_mod, hc] at hpow
      norm_num at hpow
  · -- `q % 5 = 3`
    have hb : (q ^ 4) % 5 = 1 := by
      rw [Nat.pow_mod, hc]
    rw [pow_mod_five hb] at hpow
    have hr : (f + 1) % 4 = 0 ∨ (f + 1) % 4 = 1 ∨ (f + 1) % 4 = 2
        ∨ (f + 1) % 4 = 3 := by
      have := Nat.mod_lt (f + 1) (show 0 < 4 by norm_num)
      omega
    refine Or.inr (Or.inr ⟨Or.inr hc, ?_⟩)
    rcases hr with hr | hr | hr | hr
    · exact hr
    · rw [hr, Nat.pow_mod, hc] at hpow
      norm_num at hpow
    · rw [hr, Nat.pow_mod, hc] at hpow
      norm_num at hpow
    · rw [hr, Nat.pow_mod, hc] at hpow
      norm_num at hpow
  · -- `q % 5 = 4`: `q ^ (f + 1) ≡ 1` forces `f` odd.
    have hb : (q ^ 4) % 5 = 1 := by
      rw [Nat.pow_mod, hc]
    rw [pow_mod_five hb] at hpow
    have hr : (f + 1) % 4 = 0 ∨ (f + 1) % 4 = 1 ∨ (f + 1) % 4 = 2
        ∨ (f + 1) % 4 = 3 := by
      have := Nat.mod_lt (f + 1) (show 0 < 4 by norm_num)
      omega
    refine Or.inr (Or.inl ⟨hc, ?_⟩)
    rcases hr with hr | hr | hr | hr
    · omega
    · rw [hr, Nat.pow_mod, hc] at hpow
      norm_num at hpow
    · omega
    · rw [hr, Nat.pow_mod, hc] at hpow
      norm_num at hpow

/-- The extracted prime of `exists_five_dvd_S`, classified. -/
theorem exists_five_dvd_S_cases {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ p ∈ n.primeFactors \ {2, 3},
      (p % 5 = 1 ∧ 5 ∣ n.factorization p + 1)
        ∨ (p % 5 = 4 ∧ (n.factorization p) % 2 = 1)
        ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ (n.factorization p + 1) % 4 = 0) := by
  obtain ⟨p, hp, hdvd⟩ := exists_five_dvd_S hA ha h3 hb
  have hpPF : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp).1
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp hpPF).1
  exact ⟨p, hp, five_dvd_S_cases hpprime.pos hdvd⟩

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
