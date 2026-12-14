import FlatProducts.Hartley

namespace FlatProducts
open Finset

/-- Evaluate the ordinary convolution, separating the first m terms from the tail. -/
theorem conv_split {m : ℕ} (a b : Word m) (z : ℂ) :
    (∑ k ∈ range m, (coeff a k : ℂ) * z^k) * (∑ k ∈ range m, (coeff b k : ℂ) * z^k) =
      (∑ k ∈ range m, (conv a b k : ℂ) * z^k) +
        z^m * ∑ h ∈ range m, (conv a b (m+h) : ℂ) * z^h := by
  let f := fun i j => (coeff b i : ℂ) * z^i * ((coeff a j : ℂ) * z^j)
  have diag (k : ℕ) : (conv a b k : ℂ) * z^k = ∑ i ∈ range (k+1), f i (k-i) := by
    simp only [conv, Int.cast_sum, Int.cast_mul, sum_mul]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    unfold f
    conv_lhs => rw [show z^k = z^i * z^(k-i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  have split : (∑ k ∈ range (m+m), (conv a b k : ℂ) * z^k) =
      (∑ k ∈ range m, (conv a b k : ℂ) * z^k) +
        z^m * ∑ h ∈ range m, (conv a b (m+h) : ℂ) * z^h := by
    rw [sum_range_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  rw [← split]
  simp_rw [diag]
  rw [sum_range_diag_flip, mul_comm, sum_mul, sum_range_add]
  have zero : ∀ i, m ≤ i → ∀ j, f i j = 0 := by
    intro i hi j
    simp [f, coeff, Nat.not_lt.mpr hi]
  rw [sum_eq_zero (s := range m) (f := fun i => ∑ j ∈ range (m+m-(m+i)), f (m+i) j)
    (fun i _ => sum_eq_zero (fun j _ => zero _ (by omega) j)), add_zero]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [mul_sum]
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  simp [coeff, show ¬ j < m from fun h => hj (mem_range.mpr h)]

variable {p n : ℕ} {w : ℂ}

private theorem flat_prefix (a b : Word (p*n)) (hf : truncFlat (a,b))
    (hn : 0 < n) (hw : IsPrimitiveRoot w n) :
    (∑ r ∈ range n, ‖∑ k ∈ range (p*n), (conv a b k : ℂ) *
      ((radius n : ℂ)*w^r)^k‖) ≤ 3/2 * Real.sqrt n * n := by
  let c : Word (p*n) := fun i => ⟨conv a b i, mem_Icc.mpr (hf i i.isLt)⟩
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp
    (prefix_bound c hn hw))
  apply sum_congr rfl
  intro r _
  congr 1
  apply sum_congr rfl
  intro k hk
  simp [coeff, mem_range.mp hk, c]

private theorem product_point (a b : Word (p*n)) (hn : 0 < n)
    (hw : IsPrimitiveRoot w n) (i : Fin n) :
    let z := (radius n : ℂ)*w^i.val
    |hartley w n (pack a) i| * |hartley w n (pack b) i| ≤
      4 * (3 : ℝ)^p * 3^p / n * ‖∑ k ∈ range (p*n), (conv a b k : ℂ)*z^k‖ +
      4 * (3 : ℝ)^p / n * ‖∑ h ∈ range (p*n), (conv a b (p*n+h) : ℂ)*z^h‖ := by
  intro z
  have grid : (w^i.val)^n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
  have hz : z^(p*n) = 1 / (3:ℂ)^p := by
    unfold z
    rw [Nat.mul_comm, pow_mul, mul_pow, grid, mul_one, ← Complex.ofReal_pow, radius_pow hn]
    simp
  refine (mul_le_mul (hartley_le w (pack a) i) (hartley_le w (pack b) i)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg n),
    mul_mul_mul_comm, ← norm_mul, spectrum, spectrum, pack_eval a hn _ grid,
    pack_eval b hn _ grid, mul_mul_mul_comm ((3:ℂ)^p), conv_split a b z, hz, norm_mul]
  simp only [norm_mul, norm_pow, show ‖(3:ℂ)‖ = 3 by norm_num]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)) (by positivity))
    (Nat.cast_nonneg n)).trans_eq ?_
  rw [norm_mul, norm_div, norm_one, norm_pow, show ‖(3:ℂ)‖ = 3 by norm_num]
  field_simp
  ring


theorem product_bound (a b : Word (p*n)) (hf : truncFlat (a,b))
    (hn : 0 < n) (hw : IsPrimitiveRoot w n) (hq : (3:ℝ)^p ≤ Real.sqrt n)
    (ht : (∑ r ∈ range n, ‖∑ h ∈ range (p*n), (conv a b (p*n+h) : ℂ) *
      ((radius n : ℂ)*w^r)^h‖) ≤ (n:ℝ) * (100 * (p*n : ℕ) * (1 + Real.log n))) :
    ∑ i, |hartley w n (pack a) i| * |hartley w n (pack b) i| ≤
      6 * (3:ℝ)^p * n + 400 * (3:ℝ)^p * p * (1 + Real.log n) * n := by
  refine (sum_le_sum (s := univ) (fun i _ => product_point a b hn hw i)).trans ?_
  dsimp only
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply add_le_add
  · rw [Fin.sum_univ_eq_sum_range (fun r => ‖∑ k ∈ range (p*n), (conv a b k : ℂ) *
        ((radius n : ℂ)*w^r)^k‖)]
    refine (mul_le_mul_of_nonneg_left (flat_prefix a b hf hn hw) (by positivity)).trans ?_
    calc
      _ = 6 * (3:ℝ)^p * (3^p * Real.sqrt n) := by field_simp; ring
      _ ≤ 6 * (3:ℝ)^p * (Real.sqrt n * Real.sqrt n) := by gcongr
      _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · rw [Fin.sum_univ_eq_sum_range (fun r => ‖∑ h ∈ range (p*n), (conv a b (p*n+h) : ℂ) *
        ((radius n : ℂ)*w^r)^h‖)]
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
    push_cast
    field_simp
    ring

end FlatProducts
