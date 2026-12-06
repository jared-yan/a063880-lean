/-
Part 17: Eq₅ local layer — exact 5-adic values of `S` and `U`, the
ℤ-valued differences `D₅(q, e) = v₅(S q e) − v₅(U q e)` by the class of
`q % 5`, and the balance `∑_{rest} D₅ = 2` in the case `v₂(n) = 2`,
`v₃(n) = 2`. Imports the frozen, verified `Sol63880Part16`.
-/
import Sol63880Part16

open OeisA63880

namespace Muse

/-- Powers of a number `≡ 4 (mod 5)` alternate `1, 4` modulo `5`. -/
theorem pow_mod_five_of_eq_four {q : ℕ} (hq : q % 5 = 4) (i : ℕ) :
    (q ^ i) % 5 = if i % 2 = 0 then 1 else 4 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]
    by_cases hi : i % 2 = 0
    · rw [if_pos hi, if_neg (by omega : ¬ (i + 1) % 2 = 0)]
    · rw [if_neg hi, if_pos (by omega : (i + 1) % 2 = 0)]

/-- `(X - 1) * (X + 1) + 1 = X ^ 2` for `X ≥ 1`. -/
theorem pred_mul_succ_add_one {X : ℕ} (hX : 1 ≤ X) : (X - 1) * (X + 1) + 1 = X ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, X = k + 1 := ⟨X - 1, by omega⟩
  simp [pow_two]; ring

/-- `S 5 f ≡ 1 (mod 5)`, so its 5-adic valuation is `0`. -/
theorem padicValNat_five_S_five (f : ℕ) : padicValNat 5 (S 5 f) = 0 := by
  have key : ∀ f, (S 5 f) % 5 = 1 := by
    intro f
    induction f with
    | zero => show (∑ i ∈ Finset.range 1, (5 : ℕ) ^ i) % 5 = 1; simp
    | succ f ih =>
      rw [S_succ]
      have h0 : (5 ^ (f + 1)) % 5 = 0 := by
        rw [pow_succ]; exact Nat.mul_mod_left _ _
      omega
  exact padicValNat.eq_zero_of_not_dvd (by have h := key f; omega)

/-- `U 5 f = 1 + 5^f ≡ 1 (mod 5)` (or `2` at `f = 0`), valuation `0`. -/
theorem padicValNat_five_U_five (f : ℕ) : padicValNat 5 (U 5 f) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (5 ∣ 1 + 5 ^ f)
  rcases f with _ | f
  · norm_num
  · have h0 : (5 ^ (f + 1)) % 5 = 0 := by
      rw [pow_succ]; exact Nat.mul_mod_left _ _
    omega

/-- For `q ≡ 1 (mod 5)`, `U q e ≡ 2 (mod 5)`, so its valuation is `0`. -/
theorem padicValNat_five_U_of_mod_one {q : ℕ} (hq : q % 5 = 1) (e : ℕ) :
    padicValNat 5 (U q e) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (5 ∣ 1 + q ^ e)
  have hp : (q ^ e) % 5 = 1 := by rw [Nat.pow_mod, hq, one_pow]; norm_num
  omega

/-- For `q ≡ 1 (mod 5)`: `v₅(S q e) = v₅(e + 1)` (LTE). -/
theorem padicValNat_five_S_of_mod_one {q : ℕ} (hq : q.Prime) (h1 : q % 5 = 1) (e : ℕ) :
    padicValNat 5 (S q e) = padicValNat 5 (e + 1) := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hqe : q ^ (e + 1) - 1 = S q e * (q - 1) := (S_mul_pred q e hq.one_lt.le).symm
  have hS0 : S q e ≠ 0 := (S_pos q e).ne'
  have hqm1 : q - 1 ≠ 0 := by have h := hq.one_lt; omega
  have hmul : padicValNat 5 (q ^ (e + 1) - 1)
      = padicValNat 5 (S q e) + padicValNat 5 (q - 1) := by
    rw [hqe, padicValNat.mul hS0 hqm1]
  have hxy : 5 ∣ q - 1 := by omega
  have hx : ¬ 5 ∣ q := by omega
  have hn : e + 1 ≠ 0 := by omega
  have hLTE : padicValNat 5 (q ^ (e + 1) - 1 ^ (e + 1))
      = padicValNat 5 (q - 1) + padicValNat 5 (e + 1) :=
    padicValNat.pow_sub_pow (p := 5) (x := q) (y := 1) (by norm_num) hq.one_lt hxy hx hn
  rw [one_pow] at hLTE
  omega

/-- For `q ≡ 4 (mod 5)` and even `e`, `U q e ≡ 2 (mod 5)`, valuation `0`. -/
theorem padicValNat_five_U_of_mod_four_even {q : ℕ} (hq : q % 5 = 4) {e : ℕ}
    (he : e % 2 = 0) : padicValNat 5 (U q e) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  show ¬ (5 ∣ 1 + q ^ e)
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr he
  have hp : (q ^ e) % 5 = 1 := by
    rw [hk, show k + k = 2 * k from by ring, pow_mul]
    rw [Nat.pow_mod]
    have h2 : (q ^ 2) % 5 = 1 := by rw [Nat.pow_mod, hq]
    rw [h2, one_pow]; norm_num
  omega

/-- For `q ≡ 4 (mod 5)` and odd `e`: `v₅(U q e) = v₅(q + 1) + v₅(e)` (LTE). -/
theorem padicValNat_five_U_of_mod_four_odd {q : ℕ} (hq : q % 5 = 4) {e : ℕ}
    (he : e % 2 = 1) :
    padicValNat 5 (U q e) = padicValNat 5 (q + 1) + padicValNat 5 e := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hxy : 5 ∣ q + 1 := by omega
  have hx : ¬ 5 ∣ q := by omega
  have h := padicValNat.pow_add_pow (p := 5) (x := q) (y := 1) (by norm_num) hxy hx
    (Nat.odd_iff.mpr he)
  rw [one_pow] at h
  show padicValNat 5 (1 + q ^ e) = _
  rw [add_comm]
  exact h

/-- For `q ≡ 4 (mod 5)` and even `e`, `S q e ≡ 1 (mod 5)`, valuation `0`. -/
theorem padicValNat_five_S_of_mod_four_even {q : ℕ} (hq : q % 5 = 4) {e : ℕ}
    (he : e % 2 = 0) : padicValNat 5 (S q e) = 0 := by
  have key : ∀ k, (S q (2 * k)) % 5 = 1 := by
    intro k
    induction k with
    | zero => show (∑ i ∈ Finset.range 1, q ^ i) % 5 = 1; simp
    | succ k ih =>
      have h1 : S q (2 * (k + 1)) = S q (2 * k) + q ^ (2 * k + 1) + q ^ (2 * k + 2) := by
        have e1 := S_succ q (2 * k + 1)
        have e2 := S_succ q (2 * k)
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 from by ring, e1, e2,
          show 2 * k + 1 + 1 = 2 * k + 2 from by ring]
      rw [h1]
      have hp1 := pow_mod_five_of_eq_four hq (2 * k + 1)
      have hp2 := pow_mod_five_of_eq_four hq (2 * k + 2)
      rw [if_neg (by omega : ¬ (2 * k + 1) % 2 = 0)] at hp1
      rw [if_pos (by omega : (2 * k + 2) % 2 = 0)] at hp2
      omega
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr he
  exact padicValNat.eq_zero_of_not_dvd (by
    have h := key k
    rw [hk, show k + k = 2 * k from by ring]
    omega)

/-- For `q ≡ 4 (mod 5)` and odd `e`: `v₅(S q e) = v₅(q + 1) + v₅((e + 1) / 2)` (LTE). -/
theorem padicValNat_five_S_of_mod_four_odd {q : ℕ} (hq : q.Prime) (h2 : q % 5 = 4) {e : ℕ}
    (he : e % 2 = 1) :
    padicValNat 5 (S q e) = padicValNat 5 (q + 1) + padicValNat 5 ((e + 1) / 2) := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  set m := (e + 1) / 2 with hm
  have hm2 : 2 * m = e + 1 := by omega
  have hm0 : m ≠ 0 := by omega
  have hq2mod : (q ^ 2) % 5 = 1 := by rw [Nat.pow_mod, h2]
  have hfact : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have h := pred_mul_succ_add_one (X := q) hq.pos
    omega
  have hv1 : padicValNat 5 (q ^ 2 - 1) = padicValNat 5 (q + 1) := by
    rw [hfact, padicValNat.mul (by have h := hq.one_lt; omega) (by positivity)]
    have hz : padicValNat 5 (q - 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (by omega)
    rw [hz, zero_add]
  have hxy : 5 ∣ q ^ 2 - 1 := by omega
  have hx : ¬ 5 ∣ q ^ 2 := by omega
  have hLTE : padicValNat 5 ((q ^ 2) ^ m - 1 ^ m)
      = padicValNat 5 (q ^ 2 - 1) + padicValNat 5 m :=
    padicValNat.pow_sub_pow (p := 5) (x := q ^ 2) (y := 1) (by norm_num)
      (by nlinarith [hq.one_lt]) hxy hx hm0
  rw [one_pow] at hLTE
  have hpow : q ^ (e + 1) = (q ^ 2) ^ m := by rw [← hm2, pow_mul]
  have hqe : q ^ (e + 1) - 1 = S q e * (q - 1) := (S_mul_pred q e hq.one_lt.le).symm
  have hmul : padicValNat 5 (q ^ (e + 1) - 1)
      = padicValNat 5 (S q e) + padicValNat 5 (q - 1) := by
    rw [hqe, padicValNat.mul (S_pos q e).ne' (by have h := hq.one_lt; omega)]
  have hz : padicValNat 5 (q - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [hpow] at hmul
  omega

/-- For `q ≡ 2` or `3 (mod 5)`: `v₅(U q f)` is nonzero only when `f % 4 = 2`,
in which case LTE at `q² + 1` applies. -/
theorem padicValNat_five_U_of_mod_two_three {q : ℕ} (h23 : q % 5 = 2 ∨ q % 5 = 3) {f : ℕ} :
    padicValNat 5 (U q f)
      = if f % 4 = 2 then padicValNat 5 (q ^ 2 + 1) + padicValNat 5 (f / 2) else 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hq2 : (q ^ 2) % 5 = 4 := by
    rcases h23 with hc | hc <;> rw [Nat.pow_mod, hc]
  by_cases hf : f % 4 = 2
  · rw [if_pos hf]
    have hf2 : (f / 2) % 2 = 1 := by omega
    have hpow : q ^ f = (q ^ 2) ^ (f / 2) := by
      rw [← pow_mul']; congr 1; omega
    have hxy : 5 ∣ q ^ 2 + 1 := by omega
    have hx : ¬ 5 ∣ q ^ 2 := by omega
    have h := padicValNat.pow_add_pow (p := 5) (x := q ^ 2) (y := 1) (by norm_num)
      hxy hx (Nat.odd_iff.mpr hf2)
    rw [one_pow] at h
    show padicValNat 5 (1 + q ^ f) = _
    rw [hpow, show (1 : ℕ) + (q ^ 2) ^ (f / 2) = (q ^ 2) ^ (f / 2) + 1 from by ring]
    exact h
  · rw [if_neg hf]
    refine padicValNat.eq_zero_of_not_dvd ?_
    show ¬ (5 ∣ 1 + q ^ f)
    intro hdvd
    have hpe : (q ^ f) % 5 = 4 := by omega
    have hb : (q ^ 4) % 5 = 1 := by
      rcases h23 with hc | hc <;> rw [Nat.pow_mod, hc]
    rw [pow_mod_five hb] at hpe
    have hr : f % 4 = 0 ∨ f % 4 = 1 ∨ f % 4 = 2 ∨ f % 4 = 3 := by
      have := Nat.mod_lt f (show 0 < 4 by norm_num)
      omega
    rcases hr with hr | hr | hr | hr
    · rw [hr] at hpe; simp at hpe
    · rw [hr, pow_one] at hpe; omega
    · exact absurd hr hf
    · rw [hr, Nat.pow_mod] at hpe
      rcases h23 with hc | hc <;> rw [hc] at hpe <;> norm_num at hpe

/-- For `q ≡ 2` or `3 (mod 5)`: `v₅(S q f)` is nonzero only when `(f + 1) % 4 = 0`,
in which case LTE at `q² + 1` applies. -/
theorem padicValNat_five_S_of_mod_two_three {q : ℕ} (hq : q.Prime)
    (h23 : q % 5 = 2 ∨ q % 5 = 3) {f : ℕ} :
    padicValNat 5 (S q f)
      = if (f + 1) % 4 = 0 then padicValNat 5 (q ^ 2 + 1) + padicValNat 5 ((f + 1) / 4)
        else 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hq2 : (q ^ 2) % 5 = 4 := by
    rcases h23 with hc | hc <;> rw [Nat.pow_mod, hc]
  by_cases hf : (f + 1) % 4 = 0
  · rw [if_pos hf]
    set m := (f + 1) / 4 with hm
    have hm4 : 4 * m = f + 1 := by omega
    have hm0 : m ≠ 0 := by omega
    have hq2lt : 1 < q ^ 2 := by nlinarith [hq.one_lt]
    have hq4lt : 1 < q ^ 4 := by
      have h44 : (q ^ 2) ^ 2 = q ^ 4 := by rw [← pow_mul]
      have hsq : 1 < (q ^ 2) ^ 2 := by nlinarith [hq2lt]
      omega
    have hfact4 : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by
      have h := pred_mul_succ_add_one (X := q ^ 2) (Nat.one_le_pow _ _ hq.pos)
      have h44 : (q ^ 2) ^ 2 = q ^ 4 := by rw [← pow_mul]
      omega
    have hv4 : padicValNat 5 (q ^ 4 - 1) = padicValNat 5 (q ^ 2 + 1) := by
      rw [hfact4, padicValNat.mul (by omega) (by positivity)]
      have hz : padicValNat 5 (q ^ 2 - 1) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by omega)
      rw [hz, zero_add]
    have hxy : 5 ∣ q ^ 4 - 1 := by
      rw [hfact4]; exact Dvd.dvd.mul_left (by omega : 5 ∣ q ^ 2 + 1) _
    have hx : ¬ 5 ∣ q ^ 4 := by
      have hb : (q ^ 4) % 5 = 1 := by
        rcases h23 with hc | hc <;> rw [Nat.pow_mod, hc]
      omega
    have hLTE : padicValNat 5 ((q ^ 4) ^ m - 1 ^ m)
        = padicValNat 5 (q ^ 4 - 1) + padicValNat 5 m :=
      padicValNat.pow_sub_pow (p := 5) (x := q ^ 4) (y := 1) (by norm_num) hq4lt hxy hx hm0
    rw [one_pow] at hLTE
    have hpow : q ^ (f + 1) = (q ^ 4) ^ m := by rw [← hm4, pow_mul]
    have hqe : q ^ (f + 1) - 1 = S q f * (q - 1) := (S_mul_pred q f hq.one_lt.le).symm
    have hmul : padicValNat 5 (q ^ (f + 1) - 1)
        = padicValNat 5 (S q f) + padicValNat 5 (q - 1) := by
      rw [hqe, padicValNat.mul (S_pos q f).ne' (by have h := hq.one_lt; omega)]
    have hz : padicValNat 5 (q - 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (by omega)
    rw [hpow] at hmul
    omega
  · rw [if_neg hf]
    refine padicValNat.eq_zero_of_not_dvd ?_
    intro hdvd
    rcases five_dvd_S_cases hq.pos hdvd with ⟨h1, -⟩ | ⟨h4, -⟩ | ⟨-, h5⟩
    · omega
    · omega
    · exact hf h5

/-- The `5`-adic difference for `q ≡ 1 (mod 5)`. -/
theorem v5_diff_of_mod_one {q e : ℕ} (hq : q.Prime) (h1 : q % 5 = 1) :
    (padicValNat 5 (S q e) : ℤ) - (padicValNat 5 (U q e) : ℤ)
      = (padicValNat 5 (e + 1) : ℤ) := by
  rw [padicValNat_five_S_of_mod_one hq h1, padicValNat_five_U_of_mod_one h1]
  simp

/-- The `5`-adic difference for `q ≡ 4 (mod 5)` and even `e` is `0`. -/
theorem v5_diff_of_mod_four_even {q e : ℕ} (h2 : q % 5 = 4) (he : e % 2 = 0) :
    (padicValNat 5 (S q e) : ℤ) - (padicValNat 5 (U q e) : ℤ) = 0 := by
  rw [padicValNat_five_S_of_mod_four_even h2 he, padicValNat_five_U_of_mod_four_even h2 he]
  simp

/-- The `5`-adic difference for `q ≡ 4 (mod 5)` and odd `e`:
the `v₅(q + 1)` terms cancel. -/
theorem v5_diff_of_mod_four_odd {q e : ℕ} (hq : q.Prime) (h2 : q % 5 = 4) (he : e % 2 = 1) :
    (padicValNat 5 (S q e) : ℤ) - (padicValNat 5 (U q e) : ℤ)
      = (padicValNat 5 ((e + 1) / 2) : ℤ) - (padicValNat 5 e : ℤ) := by
  rw [padicValNat_five_S_of_mod_four_odd hq h2 he, padicValNat_five_U_of_mod_four_odd h2 he]
  push_cast
  ring

/-- The `5`-adic difference for `q ≡ 2` or `3 (mod 5)`, in if-form. -/
theorem v5_diff_of_mod_two_three {q e : ℕ} (hq : q.Prime) (h23 : q % 5 = 2 ∨ q % 5 = 3) :
    (padicValNat 5 (S q e) : ℤ) - (padicValNat 5 (U q e) : ℤ)
      = (if (e + 1) % 4 = 0 then (padicValNat 5 (q ^ 2 + 1) : ℤ)
            + (padicValNat 5 ((e + 1) / 4) : ℤ) else 0)
        - (if e % 4 = 2 then (padicValNat 5 (q ^ 2 + 1) : ℤ)
            + (padicValNat 5 (e / 2) : ℤ) else 0) := by
  rw [padicValNat_five_S_of_mod_two_three hq h23, padicValNat_five_U_of_mod_two_three h23]
  by_cases hA : (e + 1) % 4 = 0 <;> by_cases hB : e % 4 = 2 <;> simp [hA, hB]

/-- The `5`-adic difference for `q = 5` is `0`. -/
theorem v5_diff_of_mod_zero {q e : ℕ} (hq : q.Prime) (h0 : q % 5 = 0) :
    (padicValNat 5 (S q e) : ℤ) - (padicValNat 5 (U q e) : ℤ) = 0 := by
  have hq5 : q = 5 := by
    have h := hq.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0)
    rcases h with h | h
    · norm_num at h
    · exact h.symm
  rw [hq5, padicValNat_five_S_five, padicValNat_five_U_five]
  simp

/-- The `5`-adic balance over the rest set: the differences sum to `2`. -/
theorem eq5_balance {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∑ r ∈ n.primeFactors \ {2, 3},
        ((padicValNat 5 (S r (n.factorization r)) : ℤ)
          - (padicValNat 5 (U r (n.factorization r)) : ℤ)) = 2 := by
  have h := eq5_rest hA ha h3 hb
  have hcast : ((∑ r ∈ n.primeFactors \ {2, 3},
        padicValNat 5 (S r (n.factorization r)) : ℕ) : ℤ)
      = 2 + ((∑ r ∈ n.primeFactors \ {2, 3},
        padicValNat 5 (U r (n.factorization r)) : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_sum, Nat.cast_sum] at hcast
  rw [Finset.sum_sub_distrib]
  linarith [hcast]

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
