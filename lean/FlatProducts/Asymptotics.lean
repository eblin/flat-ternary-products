import FlatProducts.Growth

namespace FlatProducts
open Filter Real

/-- One packed block costs at most a fixed power of the logarithm beyond its
balanced-ternary alphabet. -/
private theorem block_cost {m p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hnm : n ≤ m) (hpl : (p : ℝ) ≤ log m) (hl : 10000 ≤ log (log m)) :
    let K := 1000 * (3 : ℝ)^p * p * (1 + log n)
    10000 * K * (1 + log (n*K))^2 ≤ (3 : ℝ)^p * exp (9 * log (log m)) := by
  intro K
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlm : 1 ≤ log m := hp'.trans hpl
  have hlm' : 0 < log m := by linarith
  have hln := log_nonneg hn'
  have hnm' := log_le_log (by positivity : 0 < (n : ℝ)) (show (n : ℝ) ≤ m by exact_mod_cast hnm)
  have hk : 1 ≤ K := by
    unfold K
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) hp')
      (by linarith)
  have hk' : 0 < K := by linarith
  have hklog : log K ≤ p * log 3 + 4 * log (log m) := by
    have h1 := log_le_log (by positivity : 0 < (p : ℝ)) hpl
    have h2 := log_le_log (show 0 < 1 + log n by linarith)
      (show 1 + log n ≤ 2 * log m by linarith)
    rw [log_mul (by norm_num) hlm'.ne'] at h2
    unfold K
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), log_pow]
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 1000 by norm_num),
      log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hnk := log_nonneg (one_le_mul_of_one_le_of_one_le hn' hk)
  have hu : 1 + log (n*K) ≤ 8 * log m := by
    rw [log_mul (by positivity) hk'.ne']
    have h3 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num))
      (show (0 : ℝ) ≤ p by positivity)
    linarith [log_le_sub_one_of_pos hlm']
  have hu' := log_le_log (by positivity) hu
  rw [log_mul (by norm_num) hlm'.ne'] at hu'
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hk'.ne', log_pow,
    log_mul (show (3 : ℝ)^p ≠ 0 by positivity) (by positivity), log_pow, log_exp]
  push_cast
  linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 10000 by norm_num),
    log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)]


/-- For a logarithmic block length, there are enough blocks to ensure
the Fourier prefix term is absorbed by the alphabet size. -/
private theorem enough_blocks {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (h : (p : ℝ) ≤ log m / 10) : 9^p ≤ m / p := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  have claim : (9 : ℝ)^p * p ≤ m := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow]
    have h9 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num))
      (show (0 : ℝ) ≤ p by positivity)
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < p by positivity)]
  exact_mod_cast claim

/-- The incomplete final block costs at most one further logarithmic factor
per packed coordinate. -/
private theorem remainder_cost {m n r : ℕ} (h : r ≤ n) (hl : 10000 ≤ log (log m)) :
    (9 : ℝ)^r ≤ exp (n * log (log m)) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_exp]
  exact mul_le_mul (by exact_mod_cast h)
    (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)])
    (log_nonneg (by norm_num)) (by positivity)

/-- A packed bound with logarithmic losses implies the required estimate at
all sufficiently large lengths, including those with an incomplete block. -/
theorem estimate_of_packed (h : ∀ p n : ℕ, 0 < p → 0 < n → (3 : ℝ)^p ≤ Real.sqrt n →
    let K := 1000 * (3 : ℝ)^p * p * (1 + Real.log n)
    (T (p*n) : ℝ) ≤ (10000*K*(1+Real.log (n*K))^2)^n) : TruncatedEstimate := by
  refine ⟨200, ?_⟩
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 10),
    (tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop 10000)] with m hm hl hl₂
  change 10000 ≤ log (log m) at hl₂
  change 10 ≤ log m at hl
  let p := ⌊log m / 10⌋₊
  let n := m / p
  have hp₁ : (p : ℝ) ≤ log m / 10 := Nat.floor_le (by linarith)
  have hp₂ : log m / 10 < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : 0 < p := by
    have : 0 < (p : ℝ) := by linarith
    exact_mod_cast this
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsize : 9^p ≤ n := enough_blocks hm hp hp₁
  have hpn : p ≤ n := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) p)).trans hsize
  have hn : 0 < n := hp.trans_le hpn
  have hnm : n ≤ m := Nat.div_le_self _ _
  have hq : (3 : ℝ)^p ≤ √n := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
    exact_mod_cast hsize
  have hlen : p*n ≤ m := Nat.mul_div_le _ _
  have hr : m-p*n ≤ n := by
    have hmod : m % p + p*n = m := Nat.mod_add_div m p
    have := Nat.mod_lt m hp
    omega
  have ht : (T m : ℝ) ≤ 9^(m-p*n) * (T (p*n) : ℝ) := by exact_mod_cast truncation hlen
  have hb := (h p n hp hn hq).trans (pow_le_pow_left₀ (by
    have := log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    positivity) (block_cost hp hn hnm (by linarith) hl₂) n)
  refine ht.trans ((mul_le_mul (remainder_cost hr hl₂) hb (by positivity) (by positivity)).trans ?_)
  rw [mul_pow, ← pow_mul, ← exp_nat_mul, mul_left_comm, ← exp_add]
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hlen) _ (by positivity) (by positivity)
  apply exp_le_exp.mpr
  rw [le_div_iff₀ (show 0 < log m by linarith)]
  have hnlog : (n : ℝ) * log m ≤ 20 * m := by
    have hlen' : (p : ℝ) * n ≤ m := by exact_mod_cast hlen
    linarith [mul_le_mul_of_nonneg_left (show log m ≤ 20 * p by linarith)
      (show (0 : ℝ) ≤ n by positivity)]
  linarith [mul_le_mul_of_nonneg_right hnlog (show 0 ≤ log (log m) by linarith)]

end FlatProducts
