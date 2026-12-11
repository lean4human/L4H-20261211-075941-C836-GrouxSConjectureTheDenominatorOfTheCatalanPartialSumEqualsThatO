import Target

/-- Closed form of `grouxQ` without integer powers. -/
lemma grouxQ_eq (n : ℕ) :
    grouxQ n = 4 * (Nat.centralBinom n : ℚ) / (((n : ℚ) + 1) * (4 : ℚ) ^ n) := by
  unfold grouxQ
  rw [zpow_sub₀ (by norm_num : (4 : ℚ) ≠ 0), zpow_natCast, zpow_one]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp

/-- The ratio step: `(2n+4) q_{n+1} = (2n+1) q_n`. -/
lemma grouxQ_step (n : ℕ) :
    (2 * (n : ℚ) + 4) * grouxQ (n + 1) = (2 * (n : ℚ) + 1) * grouxQ n := by
  have hrec : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ)
      = 2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hc : (Nat.centralBinom (n + 1) : ℚ)
      = 2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) / ((n : ℚ) + 1) := by
    rw [eq_div_iff h1, mul_comm]
    exact hrec
  rw [grouxQ_eq, grouxQ_eq, hc]
  push_cast
  have h2 : (4 : ℚ) ^ n ≠ 0 := by positivity
  have h3 : ((n : ℚ) + 1 + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Mostert's identity: `S_n = 4 - (2n+1) q_n` for `n ≥ 1`. -/
lemma grouxS_closed (n : ℕ) (hn : 1 ≤ n) :
    grouxS n = 4 - ((2 * n + 1 : ℕ) : ℚ) * grouxQ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hcb : Nat.centralBinom 1 = 2 := by decide
    rw [grouxS, Finset.Icc_self, Finset.sum_singleton, grouxQ_eq, hcb]
    norm_num
  | succ n hn ih =>
    rw [grouxS, Finset.sum_Icc_succ_top (by omega), ← grouxS, ih]
    have := grouxQ_step n
    push_cast
    linear_combination this

/-- For `n = m + 1`, `q_n` is the Catalan number divided by `4^m`. -/
lemma grouxQ_succ_eq_catalan (m : ℕ) :
    grouxQ (m + 1) = (catalan (m + 1) : ℚ) / (4 : ℚ) ^ m := by
  unfold grouxQ
  have h1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
  rw [h1, zpow_natCast, ← succ_mul_catalan_eq_centralBinom]
  congr 1
  push_cast
  have h2 : ((m : ℚ) + 1 + 1) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ h2

lemma grouxQ_den_dvd (m : ℕ) : (grouxQ (m + 1)).den ∣ 4 ^ m := by
  rw [grouxQ_succ_eq_catalan]
  have h : (catalan (m + 1) : ℚ) / (4 : ℚ) ^ m
      = (((catalan (m + 1) : ℤ) : ℚ) / (((4 : ℤ) ^ m : ℤ) : ℚ)) := by
    push_cast; rfl
  rw [h, ← Rat.divInt_eq_div]
  have := Rat.den_dvd (catalan (m + 1) : ℤ) ((4 : ℤ) ^ m)
  exact_mod_cast this

/-- Multiplying by a natural number coprime to the denominator keeps the denominator. -/
lemma den_natCast_mul_of_coprime (k : ℕ) (q : ℚ) (h : Nat.Coprime k q.den) :
    ((k : ℚ) * q).den = q.den := by
  rw [Rat.mul_den, Rat.num_natCast, Rat.den_natCast, one_mul]
  have hg : Nat.gcd ((k : ℤ) * q.num).natAbs q.den = 1 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.Coprime.mul_left h q.reduced
  rw [hg, Nat.div_one]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [grouxS_closed (m + 1) hn]
  have h4 : (4 : ℚ) = ((4 : ℤ) : ℚ) := by norm_num
  rw [h4, Rat.intCast_sub_den]
  apply den_natCast_mul_of_coprime
  have hodd : Nat.Coprime (2 * (m + 1) + 1) 2 := by
    rw [Nat.coprime_two_right]
    exact ⟨m + 1, rfl⟩
  have hcop : Nat.Coprime (2 * (m + 1) + 1) (4 ^ m) := by
    have : (4 : ℕ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [this]
    exact Nat.Coprime.pow_right _ hodd
  exact Nat.Coprime.coprime_dvd_right (grouxQ_den_dvd m) hcop
