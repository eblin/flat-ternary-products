import FlatProducts.Fourier

namespace FlatProducts
open Finset Complex
open scoped ComplexConjugate

variable {n : ℕ} {w : ℂ}

noncomputable def spectrum (w : ℂ) (u : Fin n → ℝ) (r : ℕ) : ℂ :=
  ∑ i : Fin n, (u i : ℂ) * (w^r)^i.val

/-- The normalized discrete Hartley transform uses one real coordinate per frequency. -/
noncomputable def hartley (w : ℂ) (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u r := ((spectrum w u r).re + (spectrum w u r).im) / Real.sqrt n
  map_add' u v := by
    ext r
    simp only [spectrum, Pi.add_apply, ofReal_add, add_mul, sum_add_distrib, add_re, add_im]
    ring
  map_smul' c u := by
    ext r
    simp only [spectrum, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_assoc, ← mul_sum,
      RingHom.id_apply, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    ring

private theorem spectrum_neg [NeZero n] (hw : IsPrimitiveRoot w n)
    (u : Fin n → ℝ) (r : Fin n) :
    spectrum w u (-r : Fin n) = conj (spectrum w u r) := by
  have h : w^(-r : Fin n).val = conj (w^r.val) := by
    by_cases hr : r = 0
    · simp [hr]
    have hu : ‖w‖ = 1 := norm_eq_one_of_pow_eq_one hw.pow_eq_one (NeZero.ne n)
    apply mul_left_cancel₀ (pow_ne_zero r.val (show w ≠ 0 by intro e; simp [e] at hu))
    rw [Fin.val_neg, if_neg hr, ← pow_add, Nat.add_sub_of_le r.isLt.le, hw.pow_eq_one,
      mul_conj, normSq_eq_norm_sq, norm_pow, hu]
    simp
  simp [spectrum, h, map_sum]

theorem hartley_iso (hn : 0 < n) (hw : IsPrimitiveRoot w n) (u : Fin n → ℝ) :
    ∑ i, (hartley w n u i)^2 = ∑ i, (u i)^2 := by
  letI : NeZero n := ⟨hn.ne'⟩
  have h := Equiv.sum_comp (Equiv.neg (Fin n)) (fun i => (hartley w n u i)^2)
  have hp : ∑ i : Fin n, ‖spectrum w u i‖^2 = (n : ℝ) * ∑ i, (u i)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => ‖spectrum w u r‖^2)]
    exact parseval hw u
  have e : ∑ i : Fin n, ((hartley w n u (-i))^2 + (hartley w n u i)^2) =
      2 * (∑ i : Fin n, ‖spectrum w u i‖^2) / n := by
    rw [mul_sum, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [hartley, LinearMap.coe_mk, AddHom.coe_mk, spectrum_neg hw,
      conj_re, conj_im, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.sq_norm,
      normSq_apply]
    ring
  rw [sum_add_distrib, hp, mul_left_comm, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at e
  change ∑ i : Fin n, (hartley w n u (-i))^2 = _ at h
  linarith

theorem hartley_le (w : ℂ) (u : Fin n → ℝ) (r : Fin n) :
    |hartley w n u r| ≤ 2 * ‖spectrum w u r‖ / Real.sqrt n := by
  simp only [hartley, LinearMap.coe_mk, AddHom.coe_mk]
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), two_mul]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (abs_re_le_norm _) (abs_im_le_norm _))) (Real.sqrt_nonneg _)

end FlatProducts
