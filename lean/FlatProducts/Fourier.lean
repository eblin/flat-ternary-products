import FlatProducts.Packing
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum

namespace FlatProducts
open Finset Complex
open scoped ComplexConjugate

variable {n : ℕ} {w : ℂ}

theorem orthogonality (hw : IsPrimitiveRoot w n) (i j : Fin n) :
    ∑ r ∈ range n, (w^i.val * conj (w^j.val))^r = if i = j then (n : ℂ) else 0 := by
  have unit (k : ℕ) : w^k * conj (w^k) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_pow,
      norm_eq_one_of_pow_eq_one hw.pow_eq_one (by have := i.isLt; omega)]
    simp
  split
  · subst j; simp only [unit]; simp
  next h =>
    have ne : w^i.val * conj (w^j.val) ≠ 1 := by
      intro he
      apply h
      apply Fin.ext
      apply hw.pow_inj i.isLt j.isLt
      calc
        w^i.val = w^i.val * (w^j.val * conj (w^j.val)) := by rw [unit, mul_one]
        _ = w^j.val * (w^i.val * conj (w^j.val)) := by ring
        _ = w^j.val := by rw [he, mul_one]
    have hp (k : ℕ) : (w^k)^n = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    rw [geom_sum_eq ne, mul_pow, ← map_pow, hp, hp]
    simp

/-- Parseval with the unnormalized Fourier transform. -/
theorem parseval (hw : IsPrimitiveRoot w n) (u : Fin n → ℝ) :
    ∑ r ∈ range n, ‖∑ i : Fin n, (u i : ℂ) * (w^r)^i.val‖^2 =
      (n : ℝ) * ∑ i, u i ^ 2 := by
  apply Complex.ofReal_injective
  rw [ofReal_sum, ofReal_mul, ofReal_natCast, ofReal_sum]
  have expand (r : ℕ) :
      ((‖∑ i : Fin n, (u i : ℂ) * (w^r)^i.val‖^2 : ℝ) : ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, (u i : ℂ) * u j * (w^i.val * conj (w^j.val))^r := by
    rw [← normSq_eq_norm_sq, ← mul_conj, map_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul, conj_ofReal, mul_pow, ← map_pow,
      ← pow_mul w r i.val, ← pow_mul w r j.val, Nat.mul_comm r i.val,
      Nat.mul_comm r j.val, pow_mul, pow_mul]
    ring
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonality hw]
  simp [mul_ite, sq, mul_comm]

/-- In particular this applies to the flat prefix of the product. -/
theorem prefix_bound {p : ℕ} (a : Word (p*n)) (hn : 0 < n) (hw : IsPrimitiveRoot w n) :
    (∑ r ∈ range n, ‖∑ k ∈ range (p*n), (coeff a k : ℂ) * ((radius n : ℂ) * w^r)^k‖) /
      (n : ℝ) ≤ 3/2 * Real.sqrt n := by
  let X := fun r : ℕ => ‖∑ i : Fin n, (pack a i : ℂ) * (w^r)^i.val‖
  have energy : ∑ r ∈ range n, X r ^ 2 ≤ ((n : ℝ) * (3/2 * 3^p))^2 := by
    unfold X
    rw [parseval hw]
    have h : ∑ i : Fin n, (pack a i)^2 ≤ ∑ _i : Fin n, (3/2 * (3 : ℝ)^p)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (pack_bound a i).le 2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ n)).trans_eq (by ring)
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (range n) (fun _ => 1) X
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at cs
  have hs := cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt energy) (Real.sqrt_nonneg _))
  rw [Real.sqrt_sq (by positivity)] at hs
  have grid (r : ℕ) : (w^r)^n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
  unfold X at hs
  simp_rw [fun r => pack_eval a hn _ (grid r), norm_mul, norm_pow,
    show ‖(3 : ℂ)‖ = 3 by norm_num] at hs
  rw [← mul_sum] at hs
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 3^p)
  exact hs.trans_eq (by ring)

end FlatProducts
