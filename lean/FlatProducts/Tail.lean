import FlatProducts.Product
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Round

namespace FlatProducts
open Finset Complex Real
open scoped ComplexConjugate

/-! ### Part 1: Primitive roots of unity and reindexing -/

private theorem sum_primitive_root_eq {n : ℕ} (hn : 0 < n) {w z : ℂ}
    (hw : IsPrimitiveRoot w n) (hz : IsPrimitiveRoot z n) (f : ℂ → ℝ) :
    ∑ r ∈ range n, f (w ^ r) = ∑ r ∈ range n, f (z ^ r) := by
  have inj_w : Set.InjOn (fun r : ℕ => w ^ r) (range n : Set ℕ) := by
    intro a ha b hb hab
    exact hw.pow_inj (mem_range.mp ha) (mem_range.mp hb) hab
  have inj_z : Set.InjOn (fun r : ℕ => z ^ r) (range n : Set ℕ) := by
    intro a ha b hb hab
    exact hz.pow_inj (mem_range.mp ha) (mem_range.mp hb) hab
  have hsub : (range n).image (fun r => w ^ r) ⊆ (range n).image (fun r => z ^ r) := by
    haveI : NeZero n := ⟨hn.ne'⟩
    intro x hx
    obtain ⟨r, _, rfl⟩ := mem_image.mp hx
    have hpow : (w ^ r) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    obtain ⟨k, hk, hzk⟩ := hz.eq_pow_of_pow_eq_one hpow
    exact mem_image.mpr ⟨k, mem_range.mpr hk, hzk⟩
  have heq : (range n).image (fun r => w ^ r) = (range n).image (fun r => z ^ r) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn inj_w, card_image_of_injOn inj_z]
  rw [← sum_image inj_w, ← sum_image inj_z, heq]

/-! ### Part 2: Elementary radius and harmonic bounds -/

private theorem radius_pos {n : ℕ} : 0 < radius n := by
  unfold radius
  positivity

private theorem radius_lt_one {n : ℕ} (hn : 0 < n) : radius n < 1 := by
  unfold radius
  exact rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))

private theorem radius_ge_third {n : ℕ} (hn : 0 < n) : (1 : ℝ) / 3 ≤ radius n := by
  unfold radius
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : (-1 : ℝ) ≤ -(1 : ℝ) / (n : ℝ) := by
    rw [neg_div]
    exact neg_le_neg (div_le_one_of_le₀ h1 (by positivity))
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
  simpa [rpow_neg_one] using h

private theorem one_sub_radius_ge {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) / (3 * (n : ℝ)) ≤ 1 - radius n := by
  have hr0 : 0 < radius n := radius_pos
  have hr1 : radius n < 1 := radius_lt_one hn
  have hgeom : (∑ j ∈ range n, radius n ^ j) * (1 - radius n) = 1 - radius n ^ n := by
    have h := geom_sum_mul_neg (radius n) n
    linarith
  have hsum : ∑ j ∈ range n, radius n ^ j ≤ (n : ℝ) := by
    calc ∑ j ∈ range n, radius n ^ j
        ≤ ∑ _j ∈ range n, (1 : ℝ) := sum_le_sum fun j _ => pow_le_one₀ hr0.le hr1.le
      _ = (n : ℝ) := by simp
  have hpow : 1 - radius n ^ n = 2 / 3 := by
    rw [radius_pow hn]; norm_num
  have hmul : (2 : ℝ) / 3 ≤ (n : ℝ) * (1 - radius n) := by
    rw [← hpow, ← hgeom]
    exact mul_le_mul_of_nonneg_right hsum (by linarith)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * n)]
  linarith

private theorem harmonic_le {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ range n, (1 : ℝ) / (r + 1) ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hm : 0 < k + 1 := Nat.succ_pos k
      rw [sum_range_succ]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) + 1) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) + 1)) := by
          push_cast
          field_simp
          ring
        linarith
      have ih' := ih hm
      push_cast at hstep ih' ⊢
      have h2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
      rw [h2] at hstep ⊢
      linarith

/-! ### Part 3: Grid kernel estimate -/

private theorem norm_one_sub_mul_exp_ge_sin {ρ θ : ℝ} (hρ : 1 / 3 ≤ ρ)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    Real.sin (θ / 2) ≤ ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : Real.sin (θ / 2) ^ 2 ≤ ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I]
    have hre : ((1 : ℂ) - (ρ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).re =
        1 - ρ * Real.cos θ := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    have him : ((1 : ℂ) - (ρ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).im =
        -(ρ * Real.sin θ) := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [Complex.normSq_apply, hre, him]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      have hcs2 := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    nlinarith [sq_nonneg (1 - ρ), sq_nonneg (Real.sin (θ / 2))]
  nlinarith [norm_nonneg ((1 : ℂ) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))]

private theorem grid_kernel_shifted_bound {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : |δ| ≤ Real.pi / n) :
    ∑ r ∈ range n,
      (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * Complex.exp (((2 * Real.pi * r / n + δ : ℝ) : ℂ) * Complex.I)‖
      ≤ 4 * (n : ℝ) * (1 + Real.log n) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hr0 : 0 < radius n := radius_pos
  have hr1 : radius n < 1 := radius_lt_one hn
  have hr3 : 1 / 3 ≤ radius n := radius_ge_third hn
  have hδ' := abs_le.mp hδ
  have hsplit : range n = insert 0 (Ico 1 n) := by
    ext r
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hsplit, sum_insert (by simp)]
  -- r = 0 term
  have h0 : (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) *
      Complex.exp (((2 * Real.pi * (0 : ℕ) / n + δ : ℝ) : ℂ) * Complex.I)‖ ≤ 3 / 2 * (n : ℝ) := by
    have hlb : (2 : ℝ) / (3 * (n : ℝ)) ≤
        ‖(1 : ℂ) - (radius n : ℂ) * Complex.exp (((2 * Real.pi * (0 : ℕ) / n + δ : ℝ) : ℂ) * Complex.I)‖ := by
      calc (2 : ℝ) / (3 * (n : ℝ))
          ≤ 1 - radius n := one_sub_radius_ge hn
        _ = ‖(1 : ℂ)‖ - ‖(radius n : ℂ) * Complex.exp (((2 * Real.pi * (0 : ℕ) / n + δ : ℝ) : ℂ) * Complex.I)‖ := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ ‖(1 : ℂ) - (radius n : ℂ) * Complex.exp (((2 * Real.pi * (0 : ℕ) / n + δ : ℝ) : ℂ) * Complex.I)‖ :=
            norm_sub_norm_le _ _
    have hpos : (0 : ℝ) < 2 / (3 * (n : ℝ)) := by positivity
    calc (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) *
            Complex.exp (((2 * Real.pi * (0 : ℕ) / n + δ : ℝ) : ℂ) * Complex.I)‖
        ≤ 1 / (2 / (3 * (n : ℝ))) := one_div_le_one_div_of_le hpos hlb
      _ = 3 / 2 * (n : ℝ) := by field_simp
  -- 1 ≤ r < n terms
  have htail : ∑ r ∈ Ico 1 n,
      (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * Complex.exp (((2 * Real.pi * r / n + δ : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑ r ∈ Ico 1 n, (n : ℝ) * ((1 : ℝ) / r + (1 : ℝ) / ((n - r : ℕ) : ℝ)) := by
    apply sum_le_sum
    intro r hr
    have hr_lo : 1 ≤ r := (mem_Ico.mp hr).1
    have hr_hi : r < n := (mem_Ico.mp hr).2
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo
    have hnrR : (1 : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - r by omega)
    have hnr_eq : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub hr_hi.le]
    set α : ℝ := 2 * Real.pi * r / n + δ
    have hα_lo : (r : ℝ) * Real.pi / n ≤ α := by
      have h1 : (r : ℝ) * Real.pi / n ≤ (2 * (r : ℝ) - 1) * Real.pi / n := by
        apply div_le_div_of_nonneg_right _ hnR.le
        nlinarith
      have h2 : (2 * (r : ℝ) - 1) * Real.pi / n = 2 * Real.pi * r / n - Real.pi / n := by ring
      linarith [hδ'.1]
    have hα_hi : ((n - r : ℕ) : ℝ) * Real.pi / n ≤ 2 * Real.pi - α := by
      rw [hnr_eq]
      have h1 : ((n : ℝ) - r) * Real.pi / n ≤ (2 * ((n : ℝ) - r) - 1) * Real.pi / n := by
        apply div_le_div_of_nonneg_right _ hnR.le
        nlinarith [hnr_eq, hnrR]
      have h2 : (2 * ((n : ℝ) - r) - 1) * Real.pi / n =
          2 * Real.pi - 2 * Real.pi * r / n - Real.pi / n := by
        field_simp
      linarith [hδ'.2]
    have hα0 : 0 ≤ α := by
      have : (0 : ℝ) < (r : ℝ) * Real.pi / n := by positivity
      linarith
    have hα2 : α ≤ 2 * Real.pi := by
      have : (0 : ℝ) < ((n - r : ℕ) : ℝ) * Real.pi / n := by positivity
      linarith
    have hnorm : Real.sin (α / 2) ≤ ‖(1 : ℂ) - (radius n : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ :=
      norm_one_sub_mul_exp_ge_sin hr3 hα0 hα2
    by_cases hhalf : α / 2 ≤ Real.pi / 2
    · have hsin : (r : ℝ) / n ≤ Real.sin (α / 2) := by
        have hj := Real.mul_le_sin (by linarith : 0 ≤ α / 2) hhalf
        have h1 : (r : ℝ) / n ≤ 2 / Real.pi * (α / 2) := by
          have : 2 / Real.pi * (α / 2) = α / Real.pi := by field_simp
          rw [this]
          rw [div_le_div_iff₀ hnR hpi]
          have := (div_le_iff₀ hnR).mp hα_lo
          linarith
        linarith
      have hpos : (0 : ℝ) < (r : ℝ) / n := by positivity
      calc (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖
          ≤ 1 / ((r : ℝ) / n) := one_div_le_one_div_of_le hpos (hsin.trans hnorm)
        _ = (n : ℝ) * ((1 : ℝ) / r) := by field_simp
        _ ≤ (n : ℝ) * ((1 : ℝ) / r + (1 : ℝ) / ((n - r : ℕ) : ℝ)) := by
            have : (0 : ℝ) ≤ (n : ℝ) * ((1 : ℝ) / ((n - r : ℕ) : ℝ)) := by positivity
            linarith
    · push_neg at hhalf
      have hsin : ((n - r : ℕ) : ℝ) / n ≤ Real.sin (α / 2) := by
        have hj := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - α / 2) (by linarith : Real.pi - α / 2 ≤ Real.pi / 2)
        rw [Real.sin_pi_sub] at hj
        have h1 : ((n - r : ℕ) : ℝ) / n ≤ 2 / Real.pi * (Real.pi - α / 2) := by
          have : 2 / Real.pi * (Real.pi - α / 2) = (2 * Real.pi - α) / Real.pi := by field_simp
          rw [this]
          rw [div_le_div_iff₀ hnR hpi]
          have := (div_le_iff₀ hnR).mp hα_hi
          linarith
        linarith
      have hpos : (0 : ℝ) < ((n - r : ℕ) : ℝ) / n := by positivity
      calc (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖
          ≤ 1 / (((n - r : ℕ) : ℝ) / n) := one_div_le_one_div_of_le hpos (hsin.trans hnorm)
        _ = (n : ℝ) * ((1 : ℝ) / ((n - r : ℕ) : ℝ)) := by field_simp
        _ ≤ (n : ℝ) * ((1 : ℝ) / r + (1 : ℝ) / ((n - r : ℕ) : ℝ)) := by
            have : (0 : ℝ) ≤ (n : ℝ) * ((1 : ℝ) / r) := by positivity
            linarith
  have hsym : ∑ r ∈ Ico 1 n, (1 : ℝ) / ((n - r : ℕ) : ℝ) = ∑ r ∈ Ico 1 n, (1 : ℝ) / (r : ℝ) := by
    apply sum_nbij (fun r => n - r)
    · intro r hr; simp only [mem_Ico] at hr ⊢; omega
    · intro a ha b hb hab; simp only [mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega
    · intro r hr
      have hr' := mem_Ico.mp (mem_coe.mp hr)
      exact ⟨n - r, mem_coe.mpr (mem_Ico.mpr (by omega)), by dsimp only; omega⟩
    · intro r _; rfl
  have hharm : ∑ r ∈ Ico 1 n, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log n := by
    have hle : ∑ r ∈ Ico 1 n, (1 : ℝ) / (r : ℝ) ≤ ∑ r ∈ range n, (1 : ℝ) / (r + 1) := by
      have heq : ∑ r ∈ Ico 1 n, (1 : ℝ) / (r : ℝ) = ∑ r ∈ range (n - 1), (1 : ℝ) / ((r + 1 : ℕ) : ℝ) := by
        apply sum_nbij (fun r => r - 1)
        · intro r hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
        · intro a ha b hb hab; simp only [mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega
        · intro r hr
          have hr' := mem_range.mp (mem_coe.mp hr)
          exact ⟨r + 1, mem_coe.mpr (mem_Ico.mpr (by omega)), by dsimp only; omega⟩
        · intro r hr
          simp only [mem_Ico] at hr
          congr 1; exact_mod_cast (show r = r - 1 + 1 by omega)
      rw [heq]
      have hsub : range (n - 1) ⊆ range n := range_mono (Nat.sub_le n 1)
      calc ∑ r ∈ range (n - 1), (1 : ℝ) / ((r + 1 : ℕ) : ℝ)
          = ∑ r ∈ range (n - 1), (1 : ℝ) / ((r : ℝ) + 1) := by simp
        _ ≤ ∑ r ∈ range n, (1 : ℝ) / ((r : ℝ) + 1) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    exact hle.trans (harmonic_le hn)
  have hsum_tail : ∑ r ∈ Ico 1 n, (n : ℝ) * ((1 : ℝ) / r + (1 : ℝ) / ((n - r : ℕ) : ℝ))
      ≤ 2 * (n : ℝ) * (1 + Real.log n) := by
    rw [← mul_sum, sum_add_distrib, hsym]
    nlinarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  nlinarith

private theorem grid_kernel_bound {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : IsPrimitiveRoot w n)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ∑ r ∈ range n, (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * w ^ r * u‖
      ≤ 4 * (n : ℝ) * (1 + Real.log n) := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hrepl := sum_primitive_root_eq hn hw hω
    (fun z => (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * z * u‖)
  rw [hrepl]
  -- Find nearest root of unity to u⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  let θ : ℝ := Complex.arg u
  have hu_exp : u = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at h
    exact h.symm
  let t : ℝ := -(n : ℝ) * θ / (2 * Real.pi)
  let k : ℤ := round t
  let q : ℤ := k / (n : ℤ)
  let r₀ : ℕ := (k % (n : ℤ)).toNat
  have hr₀_lt : r₀ < n := by
    have hmod_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by exact_mod_cast hn.ne')
    have hmod_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hn)
    omega
  have hk_eq : (r₀ : ℤ) + (n : ℤ) * q = k := by
    have hmod_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by exact_mod_cast hn.ne')
    have hr0_cast : (r₀ : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
    rw [hr0_cast]
    exact Int.emod_add_mul_ediv k (n : ℤ)
  let δ : ℝ := θ + 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hδ : |δ| ≤ Real.pi / (n : ℝ) := by
    have hround : |t - (k : ℝ)| ≤ 1 / 2 := abs_sub_round t
    have hδ_eq : δ = -(2 * Real.pi / (n : ℝ)) * (t - (k : ℝ)) := by
      dsimp only [δ, t]
      field_simp
      ring
    rw [hδ_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / n)]
    calc 2 * Real.pi / (n : ℝ) * |t - (k : ℝ)|
        ≤ 2 * Real.pi / (n : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hround (by positivity)
      _ = Real.pi / (n : ℝ) := by ring
  have hshift : ω ^ r₀ * u = Complex.exp ((δ : ℂ) * Complex.I) := by
    rw [hu_exp]
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp_eq : (r₀ : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) + (θ : ℂ) * Complex.I =
        (δ : ℂ) * Complex.I + ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hk_cast : (k : ℂ) = (r₀ : ℂ) + (n : ℂ) * (q : ℂ) := by exact_mod_cast hk_eq.symm
      dsimp only [δ]
      push_cast
      rw [hk_cast]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hnC]
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Reindex sum over Fin n by adding ⟨r₀, hr₀_lt⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  have hfin : ∑ r ∈ range n, (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * ω ^ r * u‖ =
      ∑ x : Fin n, (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * ω ^ x.val * u‖ :=
    (Fin.sum_univ_eq_sum_range _ n).symm
  rw [hfin]
  have hcomp := Equiv.sum_comp (Equiv.addRight (⟨r₀, hr₀_lt⟩ : Fin n))
    (fun x : Fin n => (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * ω ^ x.val * u‖)
  rw [← hcomp]
  have hpow_add (x : Fin n) : ω ^ (x + ⟨r₀, hr₀_lt⟩).val = ω ^ x.val * ω ^ r₀ := by
    change ω ^ ((x.val + r₀) % n) = ω ^ x.val * ω ^ r₀
    rw [← pow_add]
    have hdiv := Nat.div_add_mod (x.val + r₀) n
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hterm (x : Fin n) :
      (radius n : ℂ) * ω ^ (x + ⟨r₀, hr₀_lt⟩).val * u =
        (radius n : ℂ) * Complex.exp (((2 * Real.pi * x.val / n + δ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc, hpow_add, mul_assoc, hshift]
    congr 1
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [Equiv.coe_addRight]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun r => (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * Complex.exp (((2 * Real.pi * r / n + δ : ℝ) : ℂ) * Complex.I)‖) n]
  exact grid_kernel_shifted_bound hn hδ

/-! ### Part 4: Polynomial convolution identity and finite DFT extraction -/

private theorem coeff_eq_zero_of_ge {m : ℕ} (a : Word m) {i : ℕ} (hi : m ≤ i) :
    coeff a i = 0 := by
  unfold coeff
  simp [Nat.not_lt.mpr hi]

private theorem conv_poly_eq {m : ℕ} (a b : Word m) (z : ℂ) :
    (∑ k ∈ range (2 * m), (conv a b k : ℂ) * z ^ k) =
      (∑ i ∈ range m, (coeff b i : ℂ) * z ^ i) *
      (∑ j ∈ range m, (coeff a j : ℂ) * z ^ j) := by
  conv_rhs => rw [mul_comm, conv_split, mul_sum]
  rw [two_mul, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

private theorem dft_orthogonality {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {k j : ℕ} (hk : k < N) (hj : j < N) :
    ∑ s ∈ range N, (ζ ^ s) ^ k * conj ((ζ ^ s) ^ j) = if k = j then (N : ℂ) else 0 := by
  have hrewrite (s : ℕ) : (ζ ^ s) ^ k * conj ((ζ ^ s) ^ j) = (ζ ^ k * conj (ζ ^ j)) ^ s := by
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm s k, Nat.mul_comm s j, pow_mul, pow_mul]
  simp_rw [hrewrite]
  simpa [Fin.mk.injEq] using orthogonality hζ ⟨k, hk⟩ ⟨j, hj⟩

private theorem tail_extraction {m : ℕ} (a b : Word m) (hm : 0 < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m)) {z : ℂ} (hz : ‖z‖ < 1) :
    ((2 * m : ℕ) : ℂ) * ∑ h ∈ range m, (conv a b (m + h) : ℂ) * z ^ h =
      ∑ s ∈ range (2 * m),
        (∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i) *
        (∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j) *
        conj (ζ ^ s) ^ m *
        ((1 - (z * conj (ζ ^ s)) ^ m) / (1 - z * conj (ζ ^ s))) := by
  have hN : 0 < 2 * m := by omega
  have hcoeff (h : ℕ) (hh : h < m) :
      ((2 * m : ℕ) : ℂ) * (conv a b (m + h) : ℂ) =
        ∑ s ∈ range (2 * m),
          (∑ k ∈ range (2 * m), (conv a b k : ℂ) * (ζ ^ s) ^ k) * conj (ζ ^ s) ^ (m + h) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    have hinner (k : ℕ) (hk : k ∈ range (2 * m)) :
        ∑ s ∈ range (2 * m), (conv a b k : ℂ) * (ζ ^ s) ^ k * conj (ζ ^ s) ^ (m + h) =
          if k = m + h then (conv a b k : ℂ) * ((2 * m : ℕ) : ℂ) else 0 := by
      simp_rw [mul_assoc, ← mul_sum, ← map_pow (starRingEnd ℂ) (ζ ^ _) (m + h)]
      rw [dft_orthogonality hζ (mem_range.mp hk) (by omega)]
      simp [mul_ite]
    rw [sum_congr rfl hinner]
    rw [sum_ite_eq' (range (2 * m)) (m + h)]
    rw [if_pos (mem_range.mpr (by omega)), mul_comm]
  rw [mul_sum]
  have hstep1 : (∑ h ∈ range m, ((2 * m : ℕ) : ℂ) * ((conv a b (m + h) : ℂ) * z ^ h)) =
      ∑ h ∈ range m, ∑ s ∈ range (2 * m),
        (∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i) *
        (∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j) *
        conj (ζ ^ s) ^ m * (z * conj (ζ ^ s)) ^ h := by
    apply sum_congr rfl
    intro h hh
    rw [← mul_assoc, hcoeff h (mem_range.mp hh), sum_mul]
    apply sum_congr rfl
    intro s _
    rw [conv_poly_eq a b (ζ ^ s), pow_add, mul_pow]
    ring
  rw [hstep1, sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum]
  congr 1
  have hnorm_u : ‖conj (ζ ^ s)‖ = 1 := by
    rw [RCLike.norm_conj, norm_pow, norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN.ne', one_pow]
  have hne : z * conj (ζ ^ s) ≠ 1 := by
    intro he
    have := congrArg norm he
    rw [norm_mul, hnorm_u, mul_one, norm_one] at this
    linarith
  rw [geom_sum_eq hne]
  have hne' : 1 - z * conj (ζ ^ s) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hne'' : z * conj (ζ ^ s) - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hne', hne'']
  ring

private theorem eval_l2_bound {m : ℕ} (a : Word m) (hm : 0 < m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m)) :
    ∑ s ∈ range (2 * m), ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ ^ 2
      ≤ ((2 * m : ℕ) : ℝ) * (m : ℝ) := by
  let u : Fin (2 * m) → ℝ := fun j => (coeff a j.val : ℝ)
  have heq (s : ℕ) :
      (∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j) =
        ∑ j : Fin (2 * m), (u j : ℂ) * (ζ ^ s) ^ j.val := by
    simp only [u, Complex.ofReal_intCast]
    rw [Fin.sum_univ_eq_sum_range (fun j => (coeff a j : ℂ) * (ζ ^ s) ^ j) (2 * m)]
    symm
    rw [← sum_subset (range_mono (by omega : m ≤ 2 * m))]
    intro j _ hjm
    have hj : m ≤ j := by simpa [mem_range] using hjm
    simp [coeff_eq_zero_of_ge a hj]
  simp_rw [heq]
  rw [parseval hζ u]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun j => (coeff a j : ℝ) ^ 2) (2 * m)]
  have htrunc : ∑ j ∈ range (2 * m), (coeff a j : ℝ) ^ 2 = ∑ j ∈ range m, (coeff a j : ℝ) ^ 2 := by
    rw [← sum_subset (range_mono (by omega : m ≤ 2 * m))]
    intro j _ hjm
    have hj : m ≤ j := by simpa [mem_range] using hjm
    simp [coeff_eq_zero_of_ge a hj]
  rw [htrunc]
  calc ∑ j ∈ range m, (coeff a j : ℝ) ^ 2
      ≤ ∑ _j ∈ range m, (1 : ℝ) := by
        apply sum_le_sum
        intro j _
        have hf := coeff_flat a j
        unfold flat at hf
        have h1 : (-1 : ℝ) ≤ (coeff a j : ℝ) := by exact_mod_cast hf.1
        have h2 : (coeff a j : ℝ) ≤ 1 := by exact_mod_cast hf.2
        nlinarith
    _ = (m : ℝ) := by simp

/-! ### Part 5: Main tail bound -/

theorem tail_bound {p n : ℕ} (a b : Word (p*n)) (hn : 0 < n) (hp : 0 < p) {w : ℂ}
    (hw : IsPrimitiveRoot w n) :
    (∑ r ∈ Finset.range n,
      ‖∑ h ∈ Finset.range (p*n), (conv a b (p*n+h) : ℂ) * ((radius n : ℂ)*w^r)^h‖)
      ≤ (n:ℝ) * (100 * (p*n : ℕ) * (1 + Real.log n)) := by
  let m : ℕ := p * n
  have hm : 0 < m := Nat.mul_pos hp hn
  have hN : 0 < 2 * m := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * m : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (2 * m) := Complex.isPrimitiveRoot_exp (2 * m) hN.ne'
  have hζ_norm (s : ℕ) : ‖conj (ζ ^ s)‖ = 1 := by
    rw [RCLike.norm_conj, norm_pow, norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN.ne', one_pow]
  have hw_norm (r : ℕ) : ‖w ^ r‖ = 1 := by
    rw [norm_pow, norm_eq_one_of_pow_eq_one hw.pow_eq_one hn.ne', one_pow]
  have hr0 : 0 < radius n := radius_pos
  have hr1 : radius n < 1 := radius_lt_one hn
  -- Pointwise bound for each r via tail_extraction
  have hpt (r : ℕ) :
      ((2 * m : ℕ) : ℝ) * ‖∑ h ∈ range m, (conv a b (m + h) : ℂ) * ((radius n : ℂ) * w ^ r) ^ h‖ ≤
        ∑ s ∈ range (2 * m),
          2 * ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
            ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
            ((1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * w ^ r * conj (ζ ^ s)‖) := by
    have hz : ‖(radius n : ℂ) * w ^ r‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hw_norm r, mul_one]
      exact hr1
    have hex := tail_extraction a b hm hζ hz
    have hnorm_lhs :
        ‖((2 * m : ℕ) : ℂ) * ∑ h ∈ range m, (conv a b (m + h) : ℂ) * ((radius n : ℂ) * w ^ r) ^ h‖ =
          ((2 * m : ℕ) : ℝ) * ‖∑ h ∈ range m, (conv a b (m + h) : ℂ) * ((radius n : ℂ) * w ^ r) ^ h‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [← hnorm_lhs, hex]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hζ_norm s, one_pow, mul_one, norm_div]
    have hnum : ‖(1 : ℂ) - ((radius n : ℂ) * w ^ r * conj (ζ ^ s)) ^ m‖ ≤ 2 := by
      calc ‖(1 : ℂ) - ((radius n : ℂ) * w ^ r * conj (ζ ^ s)) ^ m‖
          ≤ ‖(1 : ℂ)‖ + ‖((radius n : ℂ) * w ^ r * conj (ζ ^ s)) ^ m‖ := norm_sub_le _ _
        _ = 1 + (‖(radius n : ℂ) * w ^ r‖ * ‖conj (ζ ^ s)‖) ^ m := by
            rw [norm_one, norm_pow, norm_mul]
        _ ≤ 1 + 1 := by
            rw [hζ_norm s, mul_one]
            linarith [pow_le_one₀ (norm_nonneg _) hz.le (n := m)]
        _ = 2 := by norm_num
    have hden_pos : 0 ≤ ‖(1 : ℂ) - (radius n : ℂ) * w ^ r * conj (ζ ^ s)‖ := norm_nonneg _
    have hAB_nn : 0 ≤ ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
        ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ := by positivity
    calc ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
            ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
            (‖(1 : ℂ) - ((radius n : ℂ) * w ^ r * conj (ζ ^ s)) ^ m‖ /
              ‖(1 : ℂ) - (radius n : ℂ) * w ^ r * conj (ζ ^ s)‖)
        ≤ ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
            ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
            (2 / ‖(1 : ℂ) - (radius n : ℂ) * w ^ r * conj (ζ ^ s)‖) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hden_pos) hAB_nn
      _ = 2 * ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
            ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
            ((1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * w ^ r * conj (ζ ^ s)‖) := by ring
  -- Sum over r and swap sums
  have hsum :
      ((2 * m : ℕ) : ℝ) * ∑ r ∈ range n,
        ‖∑ h ∈ range m, (conv a b (m + h) : ℂ) * ((radius n : ℂ) * w ^ r) ^ h‖ ≤
        ∑ s ∈ range (2 * m),
          2 * ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
            ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
            (4 * (n : ℝ) * (1 + Real.log n)) := by
    rw [mul_sum]
    calc ∑ r ∈ range n, ((2 * m : ℕ) : ℝ) *
            ‖∑ h ∈ range m, (conv a b (m + h) : ℂ) * ((radius n : ℂ) * w ^ r) ^ h‖
        ≤ ∑ r ∈ range n, ∑ s ∈ range (2 * m),
            2 * ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
              ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
              ((1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * w ^ r * conj (ζ ^ s)‖) :=
          sum_le_sum fun r _ => hpt r
      _ = ∑ s ∈ range (2 * m),
            2 * ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
              ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
              (∑ r ∈ range n, (1 : ℝ) / ‖(1 : ℂ) - (radius n : ℂ) * w ^ r * conj (ζ ^ s)‖) := by
          rw [sum_comm]
          apply sum_congr rfl; intro s _
          rw [mul_sum]
      _ ≤ ∑ s ∈ range (2 * m),
            2 * ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
              ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
              (4 * (n : ℝ) * (1 + Real.log n)) := by
          apply sum_le_sum; intro s _
          exact mul_le_mul_of_nonneg_left (grid_kernel_bound hn hw (hζ_norm s)) (by positivity)
  -- Apply Cauchy-Schwarz and Parseval on the 2m grid
  have hcs :
      ∑ s ∈ range (2 * m),
        ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
        ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖
      ≤ ((2 * m : ℕ) : ℝ) * (m : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (range (2 * m))
      (fun s => ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖)
      (fun s => ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖)
    have hb := Real.sqrt_le_sqrt (eval_l2_bound b hm hζ)
    have ha := Real.sqrt_le_sqrt (eval_l2_bound a hm hζ)
    calc ∑ s ∈ range (2 * m),
            ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
            ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖
        ≤ Real.sqrt (∑ s ∈ range (2 * m), ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ ^ 2) *
          Real.sqrt (∑ s ∈ range (2 * m), ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ ^ 2) := h1
      _ ≤ Real.sqrt (((2 * m : ℕ) : ℝ) * (m : ℝ)) * Real.sqrt (((2 * m : ℕ) : ℝ) * (m : ℝ)) :=
          mul_le_mul hb ha (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ((2 * m : ℕ) : ℝ) * (m : ℝ) := Real.mul_self_sqrt (by positivity)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have htotal :
      ((2 * m : ℕ) : ℝ) * ∑ r ∈ range n,
        ‖∑ h ∈ range m, (conv a b (m + h) : ℂ) * ((radius n : ℂ) * w ^ r) ^ h‖ ≤
        ((2 * m : ℕ) : ℝ) * ((n : ℝ) * (100 * (m : ℕ) * (1 + Real.log n))) := by
    have hfactor :
        ∑ s ∈ range (2 * m),
          2 * ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
            ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ *
            (4 * (n : ℝ) * (1 + Real.log n)) =
        (8 * (n : ℝ) * (1 + Real.log n)) *
          ∑ s ∈ range (2 * m),
            ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
            ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ := by
      rw [mul_sum]
      apply sum_congr rfl; intro s _; ring
    rw [hfactor] at hsum
    have h8 : (8 * (n : ℝ) * (1 + Real.log n)) *
        ∑ s ∈ range (2 * m),
          ‖∑ i ∈ range m, (coeff b i : ℂ) * (ζ ^ s) ^ i‖ *
          ‖∑ j ∈ range m, (coeff a j : ℂ) * (ζ ^ s) ^ j‖ ≤
        (8 * (n : ℝ) * (1 + Real.log n)) * (((2 * m : ℕ) : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h100 : (8 * (n : ℝ) * (1 + Real.log n)) * (((2 * m : ℕ) : ℝ) * (m : ℝ)) ≤
        ((2 * m : ℕ) : ℝ) * ((n : ℝ) * (100 * (m : ℕ) * (1 + Real.log n))) := by
      have hnn : 0 ≤ ((2 * m : ℕ) : ℝ) * (n : ℝ) * (m : ℝ) * (1 + Real.log n) := by positivity
      linarith
    exact hsum.trans (h8.trans h100)
  exact le_of_mul_le_mul_left htotal (by positivity : (0 : ℝ) < ((2 * m : ℕ) : ℝ))

end FlatProducts
