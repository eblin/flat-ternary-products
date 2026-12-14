import FlatProducts.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FlatProducts
open Real Finset

/-- Append digits in increasing index order, most significant first. -/
def block (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => 3 * block d j + d j

theorem block_formula (d : ℕ → ℤ) (p : ℕ) :
    block d p = ∑ j ∈ range p, 3 ^ (p-1-j) * d j := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [block, ih, mul_sum, sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show p-i = p-1-i+1 by omega, pow_succ]
    ring

private theorem decode {d e : ℕ → ℤ} (hd : ∀ i, flat (d i)) (he : ∀ i, flat (e i))
    {p : ℕ} (h : block d p = block e p) : ∀ i < p, d i = e i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [block, block] at h
    have h₁ := hd p
    have h₂ := he p
    unfold flat at h₁ h₂
    intro i hi
    by_cases hi' : i = p
    · subst i; omega
    exact ih (by omega) i (by omega)

private theorem block_bound (d : ℕ → ℤ) (hd : ∀ i, flat (d i)) (p : ℕ) :
    2 * |block d p| ≤ 3^p - 1 := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    have h := hd p
    unfold flat at h
    rw [block, pow_succ]
    rw [abs_eq_max_neg] at ih ⊢
    omega

noncomputable def radius (n : ℕ) : ℝ := 3 ^ (-(1 : ℝ) / n)

theorem radius_pow {n : ℕ} (hn : 0 < n) : radius n ^ n = 1/3 := by
  unfold radius
  rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), div_mul_cancel₀ _ (by positivity)]
  norm_num

private theorem scale_bounds {n i : ℕ} (hi : i < n) :
    1 < 3 * radius n ^ i ∧ 3 * radius n ^ i ≤ 3 := by
  have hn : 0 < n := by omega
  have hp : 0 < radius n := by unfold radius; positivity
  have hl : radius n < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have lt : radius n ^ n < radius n ^ i := by
    exact (pow_right_strictAnti₀ hp hl) hi
  rw [radius_pow hn] at lt
  constructor
  · linarith
  · linarith [pow_le_one₀ (n := i) hp.le hl.le]

noncomputable def pack {p n : ℕ} (a : Word (p*n)) (i : Fin n) : ℝ :=
  3 * radius n ^ i.val * block (fun j => coeff a (i.val + j*n)) p

theorem pack_injective {p n : ℕ} (hn : 0 < n) :
    Function.Injective (@pack p n) := by
  intro a b hab
  apply word_ext
  intro k hk
  let i : Fin n := ⟨k%n, Nat.mod_lt k hn⟩
  have hs : 0 < 3 * radius n ^ i.val := lt_trans zero_lt_one (scale_bounds i.isLt).1
  have h := mul_left_cancel₀ hs.ne' (show 3 * radius n ^ i.val *
      (block (fun j => coeff a (i.val + j*n)) p : ℝ) =
      3 * radius n ^ i.val * (block (fun j => coeff b (i.val + j*n)) p : ℝ)
      from congrFun hab i)
  have e := decode (fun j => coeff_flat a (i.val + j*n)) (fun j => coeff_flat b (i.val + j*n))
    (Int.cast_injective h) (k/n) ((Nat.div_lt_iff_lt_mul hn).mpr hk)
  simpa [i, Nat.mul_comm (k/n) n, Nat.mod_add_div] using e

theorem pack_spacing {p n : ℕ} (a b : Word (p*n)) (i : Fin n)
    (h : pack a i ≠ pack b i) : 1 < |pack a i - pack b i| := by
  let x := block (fun j => coeff a (i.val + j*n)) p
  let y := block (fun j => coeff b (i.val + j*n)) p
  have hne : x ≠ y := fun e => h (congrArg (fun z : ℤ => 3 * radius n ^ i.val * z) e)
  have hd : (1 : ℝ) ≤ |(x : ℝ) - y| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have hs := (scale_bounds i.isLt).1
  unfold pack
  rw [← mul_sub, abs_mul, abs_of_pos (lt_trans zero_lt_one hs)]
  exact lt_of_lt_of_le hs (le_mul_of_one_le_right (by linarith) hd)

theorem pack_bound {p n : ℕ} (a : Word (p*n)) (i : Fin n) :
    |pack a i| < 3/2 * (3 : ℝ)^p := by
  have hs := scale_bounds i.isLt
  let x := block (fun j => coeff a (i.val + j*n)) p
  have hb : 2 * |(x : ℝ)| ≤ 3^p - 1 := by
    exact_mod_cast block_bound _ (fun j => coeff_flat a (i.val + j*n)) p
  unfold pack
  rw [abs_mul, abs_of_pos (lt_trans zero_lt_one hs.1)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg (x : ℝ))) (by linarith)

/- Evaluation on the Fourier grid before dividing both sides by √n.
    The identity works for every n-th root of unity. -/
private theorem eval_blocks (a : ℕ → ℤ) (n : ℕ) (z : ℂ) (hz : z^n = 1/3) (p : ℕ) :
    (∑ i ∈ range n, 3 * z^i * (block (fun j => a (i+j*n)) p : ℂ)) =
      3^p * ∑ k ∈ range (p*n), (a k : ℂ) * z^k := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, pow_succ, mul_add]
    simp only [block, Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_add, sum_add_distrib]
    congr 1
    · rw [mul_comm ((3 : ℂ)^p), mul_assoc, ← ih, mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Nat.add_comm (p*n) i, pow_add, Nat.mul_comm p n, pow_mul, hz]
      rw [div_pow, one_pow]
      field_simp

theorem pack_eval {p n : ℕ} (a : Word (p*n)) (hn : 0 < n) (w : ℂ) (hw : w^n = 1) :
    (∑ i : Fin n, (pack a i : ℂ) * w^i.val) =
      3^p * ∑ k ∈ range (p*n), (coeff a k : ℂ) * ((radius n : ℂ) * w)^k := by
  have hz : ((radius n : ℂ) * w)^n = 1/3 := by
    rw [mul_pow, hw, mul_one, ← Complex.ofReal_pow, radius_pow hn]
    norm_num
  rw [← eval_blocks (coeff a) n _ hz p, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [pack, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_intCast, mul_pow]
  ring

end FlatProducts
