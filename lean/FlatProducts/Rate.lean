import FlatProducts.Asymptotics
import FlatProducts.Product
import FlatProducts.Noise
import FlatProducts.Volume
import FlatProducts.Tail

namespace FlatProducts
open Finset

private theorem separated {p n : ℕ} (hn : 0 < n) (a b : Word (p*n)) (h : a ≠ b) :
    ∃ i, 1 ≤ |pack a i - pack b i| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show pack a ≠ pack b from fun e => h (pack_injective hn e))
  exact ⟨i, (pack_spacing a b i hi).le⟩

theorem packed_estimate (p n : ℕ) (hp : 0 < p) (hn : 0 < n) (hq : (3 : ℝ)^p ≤ Real.sqrt n) :
    let K := 1000 * (3 : ℝ)^p * p * (1 + Real.log n)
    (T (p*n) : ℝ) ≤ (10000*K*(1+Real.log (n*K))^2)^n := by
  classical
  intro K
  have hk : 1 ≤ K := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
      (by exact_mod_cast hp)) (by linarith)
  let S := univ.filter (@truncFlat (p*n))
  have hc : T (p*n) = Fintype.card ↥S := (Fintype.card_coe S).symm
  rw [hc]
  have hw := Complex.isPrimitiveRoot_exp n hn.ne'
  refine volume_count hn (fun a : ↥S => pack a.val.1) (fun a => pack a.val.2)
    (hartley _ n) (hartley_iso hn hw) ?_ K hk ?_
  · intro a b hab
    by_cases h : a.val.1 = b.val.1
    · exact Or.inr (separated hn _ _ (fun e => hab (Subtype.ext (Prod.ext h e))))
    · exact Or.inl (separated hn _ _ h)
  · intro a z t hz ht
    exact cube_bound hn hp hw _ _ z t hz ht
      (product_bound _ _ (mem_filter.mp a.property).2 hn hw hq (tail_bound _ _ hn hp hw))

/-- The quantitative upper bound at arbitrary lengths. -/
theorem truncated_estimate : TruncatedEstimate :=
  estimate_of_packed packed_estimate

/-- All four counts have exponential growth rate three. -/
theorem growth_three : GrowthThree V ∧ GrowthThree T ∧ GrowthThree F ∧ GrowthThree B :=
  growth_of_truncated_estimate truncated_estimate

end FlatProducts
