import FlatProducts.Hartley

namespace FlatProducts
open Finset

variable {n p : ℕ} {w : ℂ}

private theorem energy {x : Fin n → ℝ} {c : ℝ}
    (hn : 0 < n) (hw : IsPrimitiveRoot w n) (h : ∀ i, |x i| ≤ c) :
    ∑ i, |hartley w n x i|^2 ≤ n * c^2 := by
  simp only [sq_abs, hartley_iso hn hw]
  simpa using sum_le_sum (s := univ) (fun i _ =>
    (sq_abs (x i)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h i) 2))

private theorem noise_energy (hn : 0 < n) (hw : IsPrimitiveRoot w n)
    (x z : Fin n → ℝ) (hz : ∀ i, |z i - x i| < 1/2) :
    ∑ i, (1 + |hartley w n (z-x) i|)^2 ≤ 4 * (n:ℝ) := by
  have he := energy (x := z-x) (c := 1) hn hw
    (fun i => (hz i).le.trans (by norm_num))
  refine (sum_le_sum (s := univ) (fun i _ => show (1 + |hartley w n (z-x) i|)^2 ≤
    2 + 2 * |hartley w n (z-x) i|^2 by nlinarith [sq_nonneg (1 - |hartley w n (z-x) i|)])).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private theorem cross {x y : Fin n → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hx : ∑ i, x i ^ 2 ≤ 4 * (n:ℝ))
    (hy : ∑ i, y i ^ 2 ≤ (n:ℝ) * (2*q)^2) :
    ∑ i, x i * y i ≤ 4 * n * q := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ x y).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity), show 4 * (n:ℝ) * (n * (2*q)^2) = (4*n*q)^2 by ring,
    Real.sqrt_sq (by positivity)]

/-- Every point of the open unit cube satisfies the enlarged cost bound. -/
theorem cube_bound (hn : 0 < n) (hp : 0 < p) (hw : IsPrimitiveRoot w n)
    (a b : Word (p*n)) (z t : Fin n → ℝ)
    (hz : ∀ i, |z i - pack a i| < 1/2) (ht : ∀ i, |t i - pack b i| < 1/2)
    (h : ∑ i, |hartley w n (pack a) i| * |hartley w n (pack b) i| ≤
      6 * (3:ℝ)^p * n + 400 * (3:ℝ)^p * p * (1 + Real.log n) * n) :
    ∑ i, (1+|hartley w n z i|)*(1+|hartley w n t i|) ≤
      (n:ℝ) * (1000 * (3:ℝ)^p * p * (1 + Real.log n)) := by
  let O := hartley w n
  have pe (c : Word (p*n)) : ∑ i, |O (pack c) i|^2 ≤ (n:ℝ) * (2*3^p)^2 :=
    energy hn hw (fun i => (pack_bound c i).le.trans (by linarith [show (0:ℝ) ≤ 3^p by positivity]))
  have ne := noise_energy hn hw _ _ hz
  have nf := noise_energy hn hw _ _ ht
  have step (x y : Fin n → ℝ) (i : Fin n) :
      1 + |O y i| ≤ 1 + |O (y-x) i| + |O x i| := by
    rw [add_assoc]
    apply add_le_add_right
    rw [map_sub, Pi.sub_apply]
    exact (abs_add_le (O y i - O x i) (O x i)).trans' (by rw [sub_add_cancel])
  refine (sum_le_sum (s := univ) (fun i _ => mul_le_mul (step (pack a) z i)
    (step (pack b) t i) (by positivity) (by positivity))).trans ?_
  have expand (x y e f : ℝ) : (e+x)*(f+y) = e*f + e*y + f*x + x*y := by ring
  simp only [expand _ (|O (pack b) _|) _ _, sum_add_distrib]
  have c₁ := cross (by positivity : (0:ℝ) ≤ 3^p) ne (pe b)
  have c₂ := cross (by positivity : (0:ℝ) ≤ 3^p) nf (pe a)
  have c₃ := cross (by norm_num : (0:ℝ) ≤ 1) ne (by exact nf.trans_eq (by ring) :
    ∑ i, (1 + |hartley w n (t-pack b) i|)^2 ≤ (n:ℝ) * (2*1)^2)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq : (1:ℝ) ≤ 3^p := one_le_pow₀ (by norm_num)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hbig := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hp'
    (show 1 ≤ 1 + Real.log n by linarith)) (show 0 ≤ (n:ℝ)*3^p by positivity)
  unfold O at *
  linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) n)]

end FlatProducts
