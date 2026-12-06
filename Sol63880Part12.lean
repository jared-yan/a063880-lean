/-
Part 12: the mod-`13` classification of a factor with `13 ∣ U q f`:
by the multiplicative order of `q` modulo `13` —
order `2`: `q % 13 = 12`, `f` odd; order `4`: `q % 13 ∈ {5, 8}`, `f ≡ 2 (mod 4)`;
order `6`: `q % 13 ∈ {4, 10}`, `f ≡ 3 (mod 6)`;
order `12`: `q % 13 ∈ {2, 6, 7, 11}`, `f ≡ 6 (mod 12)`.
Finite check via the period-`12` behaviour of powers modulo `13`, split into
one lemma per residue class (a single combined check exceeds the heartbeat
limit). Imports the frozen, verified `Sol63880Part11`.
-/
import Sol63880Part11

open OeisA63880

namespace Muse

/-- Powers modulo `13` have period `12` whenever `b ^ 12 ≡ 1 (mod 13)`. -/
theorem pow_mod_thirteen {b e : ℕ} (hb13 : (b ^ 12) % 13 = 1) :
    (b ^ e) % 13 = (b ^ (e % 12)) % 13 := by
  have hdecomp : b ^ e = (b ^ 12) ^ (e / 12) * b ^ (e % 12) := by
    rw [← pow_mul', ← pow_add, show e / 12 * 12 + e % 12 = e by omega]
  rw [hdecomp, Nat.mul_mod, Nat.pow_mod, hb13]
  simp

/-- From `13 ∣ U q f`: the power residue and the exponent is nonzero. -/
theorem thirteen_dvd_U_residue {q f : ℕ} (h : 13 ∣ U q f) :
    (q ^ f) % 13 = 12 ∧ f ≠ 0 := by
  obtain ⟨c, hc⟩ := h
  have hU : U q f = 1 + q ^ f := rfl
  rw [hU] at hc
  have hmod : (q ^ f) % 13 = 12 := by
    have h0 : (1 + q ^ f) % 13 = 0 := by rw [hc]; exact Nat.mul_mod_right 13 c
    have hlt : (q ^ f) % 13 < 13 := Nat.mod_lt _ (by norm_num)
    rw [Nat.add_mod] at h0
    omega
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hmod
    norm_num at hmod
  exact ⟨hmod, hf⟩

/-- Reduce the power residue to the residue class of the base. -/
theorem thirteen_aux {q f k : ℕ} (hmod : (q ^ f) % 13 = 12) (hk : q % 13 = k)
    (hk12 : (k ^ 12) % 13 = 1) : (k ^ (f % 12)) % 13 = 12 := by
  have hper := pow_mod_thirteen (b := q % 13) (e := f) (by rw [hk]; exact hk12)
  have hpe : (q ^ f) % 13 = ((q % 13) ^ (f % 12)) % 13 := by
    rw [← hper]
    exact Nat.pow_mod q f 13
  rw [hmod, hk] at hpe
  exact hpe.symm

/-- Residue `12` (order `2`): the exponent is odd. -/
theorem thirteen_case_12 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 12) :
    f % 2 = 1 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `5` (order `4`): the exponent is `2 (mod 4)`. -/
theorem thirteen_case_5 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 5) :
    f % 4 = 2 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `8` (order `4`): the exponent is `2 (mod 4)`. -/
theorem thirteen_case_8 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 8) :
    f % 4 = 2 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `4` (order `6`): the exponent is `3 (mod 6)`. -/
theorem thirteen_case_4 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 4) :
    f % 6 = 3 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `10` (order `6`): the exponent is `3 (mod 6)`. -/
theorem thirteen_case_10 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 10) :
    f % 6 = 3 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `2` (order `12`): the exponent is `6 (mod 12)`. -/
theorem thirteen_case_2 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 2) :
    f % 12 = 6 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `6` (order `12`): the exponent is `6 (mod 12)`. -/
theorem thirteen_case_6 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 6) :
    f % 12 = 6 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `7` (order `12`): the exponent is `6 (mod 12)`. -/
theorem thirteen_case_7 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 7) :
    f % 12 = 6 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `11` (order `12`): the exponent is `6 (mod 12)`. -/
theorem thirteen_case_11 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 11) :
    f % 12 = 6 := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe <;> omega

/-- Residue `1` (order `1`): impossible. -/
theorem thirteen_case_1 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 1) :
    False := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe

/-- Residue `3` (order `3`): impossible. -/
theorem thirteen_case_3 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 3) :
    False := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe

/-- Residue `9` (order `3`): impossible. -/
theorem thirteen_case_9 {q f : ℕ} (h : 13 ∣ U q f) (hk : q % 13 = 9) :
    False := by
  have hpe := thirteen_aux (thirteen_dvd_U_residue h).1 hk (by norm_num)
  have hr12 : f % 12 = 0 ∨ f % 12 = 1 ∨ f % 12 = 2 ∨ f % 12 = 3
      ∨ f % 12 = 4 ∨ f % 12 = 5 ∨ f % 12 = 6 ∨ f % 12 = 7 ∨ f % 12 = 8
      ∨ f % 12 = 9 ∨ f % 12 = 10 ∨ f % 12 = 11 := by
    have hlt := Nat.mod_lt f (show 0 < 12 by norm_num)
    omega
  rcases hr12 with hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr|hr <;>
    rw [hr] at hpe <;> norm_num at hpe

/-- The mod-`13` case table for `13 ∣ U q f`. -/
theorem thirteen_dvd_U_cases {q f : ℕ} (h : 13 ∣ U q f) :
    (q % 13 = 12 ∧ f % 2 = 1) ∨ (q % 13 = 5 ∧ f % 4 = 2)
      ∨ (q % 13 = 8 ∧ f % 4 = 2) ∨ (q % 13 = 4 ∧ f % 6 = 3)
      ∨ (q % 13 = 10 ∧ f % 6 = 3) ∨ (q % 13 = 2 ∧ f % 12 = 6)
      ∨ (q % 13 = 6 ∧ f % 12 = 6) ∨ (q % 13 = 7 ∧ f % 12 = 6)
      ∨ (q % 13 = 11 ∧ f % 12 = 6) := by
  have hb : q % 13 = 0 ∨ q % 13 = 1 ∨ q % 13 = 2 ∨ q % 13 = 3 ∨ q % 13 = 4
      ∨ q % 13 = 5 ∨ q % 13 = 6 ∨ q % 13 = 7 ∨ q % 13 = 8 ∨ q % 13 = 9
      ∨ q % 13 = 10 ∨ q % 13 = 11 ∨ q % 13 = 12 := by
    have hlt := Nat.mod_lt q (show 0 < 13 by norm_num)
    omega
  rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
  · obtain ⟨hmod, hf⟩ := thirteen_dvd_U_residue h
    have hpe : (q ^ f) % 13 = ((q % 13) ^ f) % 13 := Nat.pow_mod q f 13
    rw [hb, Nat.zero_pow (show 0 < f by omega)] at hpe
    norm_num at hpe
    omega
  · exact (thirteen_case_1 h hb).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, thirteen_case_2 h hb⟩)))))
  · exact (thirteen_case_3 h hb).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, thirteen_case_4 h hb⟩)))
  · exact Or.inr (Or.inl ⟨hb, thirteen_case_5 h hb⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, thirteen_case_6 h hb⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, thirteen_case_7 h hb⟩)))))))
  · exact Or.inr (Or.inr (Or.inl ⟨hb, thirteen_case_8 h hb⟩))
  · exact (thirteen_case_9 h hb).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, thirteen_case_10 h hb⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, thirteen_case_11 h hb⟩)))))))
  · exact Or.inl ⟨hb, thirteen_case_12 h hb⟩

/-- Combined with the extraction: in the case `v₂(n) = 2`, `v₃(n) = 2`, some
prime `≥ 5` dividing `n` satisfies the mod-`13` case table. -/
theorem exists_thirteen_dvd_U_cases {n : ℕ} (hA : A n) (ha : n.factorization 2 = 2)
    (h3 : 3 ∈ n.primeFactors) (hb : n.factorization 3 = 2) :
    ∃ q ∈ n.primeFactors \ {2, 3},
      (q % 13 = 12 ∧ (n.factorization q) % 2 = 1)
        ∨ (q % 13 = 5 ∧ (n.factorization q) % 4 = 2)
        ∨ (q % 13 = 8 ∧ (n.factorization q) % 4 = 2)
        ∨ (q % 13 = 4 ∧ (n.factorization q) % 6 = 3)
        ∨ (q % 13 = 10 ∧ (n.factorization q) % 6 = 3)
        ∨ (q % 13 = 2 ∧ (n.factorization q) % 12 = 6)
        ∨ (q % 13 = 6 ∧ (n.factorization q) % 12 = 6)
        ∨ (q % 13 = 7 ∧ (n.factorization q) % 12 = 6)
        ∨ (q % 13 = 11 ∧ (n.factorization q) % 12 = 6) := by
  obtain ⟨q, hq, h13⟩ := exists_thirteen_dvd_U hA ha h3 hb
  exact ⟨q, hq, thirteen_dvd_U_cases h13⟩

end Muse

-- full-chain rebuild 2026-12-06

-- cold-run verification bust (BOUNDARY-01 final acceptance)
