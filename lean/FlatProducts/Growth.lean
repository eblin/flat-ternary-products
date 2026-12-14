import FlatProducts.Truncation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp

namespace FlatProducts
open Filter Real
open scoped Topology

def GrowthThree (f : ℕ → ℕ) : Prop :=
  Tendsto (fun m : ℕ => (f m : ℝ) ^ (1 / (m : ℝ))) atTop (𝓝 3)

/-- The analytic upper estimate required in the truncated-product argument. -/
def TruncatedEstimate : Prop :=
  ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
    (T m : ℝ) ≤ 3 ^ m * exp (C * m * log (log m) / log m)

private theorem squeeze_counts (f : ℕ → ℕ) (lo : ∀ m, B m ≤ f m)
    (hi : ∀ m, f m ≤ T m) (bound : TruncatedEstimate) : GrowthThree f := by
  obtain ⟨C, hC⟩ := bound
  have hl : Tendsto (fun m : ℕ => (3 : ℝ) ^ (1 - 1 / (m : ℝ))) atTop (𝓝 3) := by
    have he : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / m) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).rpow he (Or.inl (by norm_num))
  have he : Tendsto (fun m : ℕ => log (log m) / log m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun m : ℕ => 3 * exp (C * (log (log m) / log m))) atTop (𝓝 3) := by
    simpa using ((Real.continuous_exp.continuousAt.tendsto.comp (he.const_mul C)).const_mul 3)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hb : (3 : ℝ) ^ (m-1) ≤ f m := by
      exact_mod_cast (B_lower (m-1)).trans (by rw [Nat.sub_add_cancel hm]; exact lo m)
    have eq : (1 : ℝ) - 1 / m = ↑(m-1 : ℕ) * (1 / (m : ℝ)) := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      field_simp
    rw [eq, rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact rpow_le_rpow (by positivity) hb (by positivity)
  · filter_upwards [eventually_ge_atTop 1, hC] with m hm h
    have hpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hf : (f m : ℝ) ≤ T m := by exact_mod_cast hi m
    refine (rpow_le_rpow (by positivity) (hf.trans h) (by positivity : (0 : ℝ) ≤ 1 / m)).trans ?_
    rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_one_div_cancel hpos.ne', rpow_one, ← exp_mul]
    have eq : C * m * log (log m) / log m * (1 / m) = C * (log (log m) / log m) := by
      field_simp
    rw [eq]

/-- Theorem 1's four limits follow from its single quantitative upper bound. -/
theorem growth_of_truncated_estimate (h : TruncatedEstimate) :
    GrowthThree V ∧ GrowthThree T ∧ GrowthThree F ∧ GrowthThree B :=
  ⟨squeeze_counts V B_le_V V_le_T h,
   squeeze_counts T (fun m => (B_le_F m).trans (F_le_T m)) (fun _ => le_rfl) h,
   squeeze_counts F B_le_F F_le_T h,
   squeeze_counts B (fun _ => le_rfl) (fun m => (B_le_V m).trans (V_le_T m)) h⟩

end FlatProducts
