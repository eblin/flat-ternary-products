import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting packed pairs by volume

Disjoint unit cubes around the packed pairs are mapped by the measure-preserving map `(O, O)`
into the region `{D ≤ nK}`, where `D (x, y) = ∑ i, (1 + |x i|) * (1 + |y i|)`. The volume of
that region is bounded by covering it with dyadic boxes: each coordinate has at most
`log₂ (nK) + 1` dyadic bins, and AM-GM bounds the volume of every occupied box by `(16 K) ^ n`.
-/

namespace FlatProducts
open Finset MeasureTheory

/-- A map preserving sums of squares has determinant `±1`. -/
private theorem det_mul_self_of_iso {n : ℕ} (O : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (iso : ∀ z, ∑ i, (O z i) ^ 2 = ∑ i, (z i) ^ 2) :
    LinearMap.det O * LinearMap.det O = 1 := by
  have pol : ∀ z w, ∑ i, O z i * O w i = ∑ i, z i * w i := by
    intro z w
    have h1 := iso (z + w)
    have h2 := iso z
    have h3 := iso w
    simp only [map_add, Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum] at h1
    linarith
  have hM : (LinearMap.toMatrix' O).transpose * LinearMap.toMatrix' O = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix'_apply]
    rw [pol]
    rw [Matrix.one_apply]
    simp [Pi.single_apply, eq_comm]
  have h := congrArg Matrix.det hM
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, LinearMap.det_toMatrix'] at h

/-- Dyadic bin of a real number `a ≥ 1`. -/
private theorem dyadic_bin {a M : ℝ} (ha : 1 ≤ a) (haM : a ≤ M) :
    (2 : ℝ) ^ Nat.log 2 ⌊a⌋₊ ≤ a ∧ a < 2 ^ (Nat.log 2 ⌊a⌋₊ + 1) ∧
      Nat.log 2 ⌊a⌋₊ < Nat.log 2 ⌊M⌋₊ + 1 := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hfl : ⌊a⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using ha)
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h := Nat.pow_log_le_self 2 hfl
    have h' : ((2 ^ Nat.log 2 ⌊a⌋₊ : ℕ) : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast h
    have := Nat.floor_le ha0
    push_cast at h'
    linarith
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊a⌋₊
    have h' := (Nat.floor_lt ha0).mp h
    simpa using h'
  · exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_le_floor haM))

/-- AM-GM in the form needed: a product of positive terms with average at most `K`
is at most `K ^ n`. -/
private theorem prod_le_pow_of_sum_le {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {K : ℝ}
    (hK : 0 < K) (hsum : ∑ i, t i ≤ n * K) : ∏ i, t i ≤ K ^ n := by
  have h1 : ∀ i, t i ≤ K * Real.exp (t i / K - 1) := by
    intro i
    have h := Real.add_one_le_exp (t i / K - 1)
    have h2 : t i = K * (t i / K - 1 + 1) := by field_simp; ring
    calc t i = K * (t i / K - 1 + 1) := h2
      _ ≤ K * Real.exp (t i / K - 1) := mul_le_mul_of_nonneg_left h hK.le
  calc ∏ i, t i ≤ ∏ i, K * Real.exp (t i / K - 1) :=
        prod_le_prod (fun i _ => ht i) (fun i _ => h1 i)
    _ = K ^ n * Real.exp (∑ i, (t i / K - 1)) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Real.exp_sum]
    _ ≤ K ^ n * 1 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hK.le n)
        rw [Real.exp_le_one_iff, sum_sub_distrib, ← sum_div]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_nonpos]
        rw [div_le_iff₀ hK]
        exact hsum
    _ = K ^ n := mul_one _

/-- The volume of `{D ≤ nK}` via a cover by dyadic boxes. -/
private theorem volume_region_le {n : ℕ} (hn : 0 < n) (K : ℝ) (hk : 1 ≤ K) :
    volume {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, (1 + |p.1 i|) * (1 + |p.2 i|) ≤ n * K} ≤
      ENNReal.ofReal ((10000 * K * (1 + Real.log (n * K)) ^ 2) ^ n) := by
  classical
  have hK0 : (0 : ℝ) < K := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnK : (1 : ℝ) ≤ n * K := by nlinarith
  set L : ℕ := Nat.log 2 ⌊(n : ℝ) * K⌋₊ + 1 with hL
  let T : Finset (Fin n → ℕ × ℕ) := Fintype.piFinset fun _ => range L ×ˢ range L
  let Box : (Fin n → ℕ × ℕ) → Set ((Fin n → ℝ) × (Fin n → ℝ)) := fun b =>
    (Set.pi Set.univ fun i => Set.Ioo (-(2 : ℝ) ^ ((b i).1 + 1)) (2 ^ ((b i).1 + 1))) ×ˢ
      (Set.pi Set.univ fun i => Set.Ioo (-(2 : ℝ) ^ ((b i).2 + 1)) (2 ^ ((b i).2 + 1)))
  let good : (Fin n → ℕ × ℕ) → Prop := fun b => ∑ i, (2 : ℝ) ^ (b i).1 * 2 ^ (b i).2 ≤ n * K
  -- the dyadic boxes cover the region
  have hcover : {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, (1 + |p.1 i|) * (1 + |p.2 i|) ≤ n * K} ⊆
      ⋃ b ∈ T.filter good, Box b := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    have hterm : ∀ i, (1 + |p.1 i|) * (1 + |p.2 i|) ≤ n * K := fun i =>
      le_trans (single_le_sum (f := fun i => (1 + |p.1 i|) * (1 + |p.2 i|))
        (fun j _ => by positivity) (mem_univ i)) hp
    have hx : ∀ i, 1 + |p.1 i| ≤ n * K := fun i => by
      have h1 : 1 ≤ 1 + |p.2 i| := by linarith [abs_nonneg (p.2 i)]
      have h2 : 0 ≤ 1 + |p.1 i| := by positivity
      nlinarith [hterm i]
    have hy : ∀ i, 1 + |p.2 i| ≤ n * K := fun i => by
      have h1 : 1 ≤ 1 + |p.1 i| := by linarith [abs_nonneg (p.1 i)]
      have h2 : 0 ≤ 1 + |p.2 i| := by positivity
      nlinarith [hterm i]
    have bx := fun i => dyadic_bin (a := 1 + |p.1 i|) (by linarith [abs_nonneg (p.1 i)]) (hx i)
    have bY := fun i => dyadic_bin (a := 1 + |p.2 i|) (by linarith [abs_nonneg (p.2 i)]) (hy i)
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun i => (Nat.log 2 ⌊1 + |p.1 i|⌋₊, Nat.log 2 ⌊1 + |p.2 i|⌋₊), ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [mem_product, mem_range, mem_range]
        exact ⟨(bx i).2.2, (bY i).2.2⟩
      · refine le_trans (sum_le_sum fun i _ => ?_) hp
        exact mul_le_mul (bx i).1 (bY i).1 (by positivity) (by positivity)
    · refine ⟨fun i _ => ?_, fun i _ => ?_⟩
      · have h := (bx i).2.1
        rw [Set.mem_Ioo, ← abs_lt]
        linarith
      · have h := (bY i).2.1
        rw [Set.mem_Ioo, ← abs_lt]
        linarith
  -- every occupied box has volume at most `(16 K) ^ n`
  have hbox : ∀ b, good b → volume (Box b) ≤ ENNReal.ofReal ((16 * K) ^ n) := by
    intro b hb
    have hpos : ∀ j : ℕ, (0 : ℝ) ≤ 2 ^ (j + 1) - -(2 : ℝ) ^ (j + 1) := fun j => by
      have : (0 : ℝ) < 2 ^ (j + 1) := by positivity
      linarith
    have hvol : volume (Box b) = ENNReal.ofReal
        ((∏ i : Fin n, ((2 : ℝ) ^ ((b i).1 + 1) - -(2 : ℝ) ^ ((b i).1 + 1))) *
          ∏ i : Fin n, ((2 : ℝ) ^ ((b i).2 + 1) - -(2 : ℝ) ^ ((b i).2 + 1))) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ioo, Real.volume_pi_Ioo,
        ENNReal.ofReal_mul (prod_nonneg fun i _ => hpos _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hpos _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hpos _)]
    rw [hvol]
    apply ENNReal.ofReal_le_ofReal
    have heq : (∏ i : Fin n, ((2 : ℝ) ^ ((b i).1 + 1) - -(2 : ℝ) ^ ((b i).1 + 1))) *
          ∏ i : Fin n, ((2 : ℝ) ^ ((b i).2 + 1) - -(2 : ℝ) ^ ((b i).2 + 1)) =
        16 ^ n * ∏ i : Fin n, ((2 : ℝ) ^ (b i).1 * 2 ^ (b i).2) := by
      rw [← prod_mul_distrib, ← Fin.prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      ring
    rw [heq, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (prod_le_pow_of_sum_le _ (fun i => by positivity) hK0 hb) (by positivity)
  -- number of bins
  have hLle : (L : ℝ) ≤ 2 * (1 + Real.log (n * K)) := by
    have hfl : ⌊(n : ℝ) * K⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊(n : ℝ) * K⌋₊ := Nat.le_floor (by simpa using hnK)
      omega
    have h := Nat.pow_log_le_self 2 hfl
    have h' : ((2 ^ Nat.log 2 ⌊(n : ℝ) * K⌋₊ : ℕ) : ℝ) ≤ (⌊(n : ℝ) * K⌋₊ : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    have h2 : (2 : ℝ) ^ Nat.log 2 ⌊(n : ℝ) * K⌋₊ ≤ n * K :=
      h'.trans (Nat.floor_le (by linarith))
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
      norm_num at this
      linarith
    have hm : (0 : ℝ) ≤ (Nat.log 2 ⌊(n : ℝ) * K⌋₊ : ℝ) := Nat.cast_nonneg _
    rw [hL]
    push_cast
    nlinarith
  have hlog : 0 ≤ Real.log (n * K) := Real.log_nonneg hnK
  calc volume {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, (1 + |p.1 i|) * (1 + |p.2 i|) ≤ n * K}
      ≤ volume (⋃ b ∈ T.filter good, Box b) := measure_mono hcover
    _ ≤ ∑ b ∈ T.filter good, volume (Box b) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ T.filter good, ENNReal.ofReal ((16 * K) ^ n) :=
        sum_le_sum fun b hb => hbox b (mem_filter.mp hb).2
    _ = (T.filter good).card * ENNReal.ofReal ((16 * K) ^ n) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ENNReal) * ENNReal.ofReal ((16 * K) ^ n) := by
        gcongr
        exact filter_subset _ _
    _ = ENNReal.ofReal (((L : ℝ) * L * (16 * K)) ^ n) := by
        have hT : T.card = (L * L) ^ n := by
          simp [T, Fintype.card_piFinset]
        rw [hT, mul_pow (↑L * ↑L : ℝ), ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_natCast]
        push_cast
        rfl
    _ ≤ ENNReal.ofReal ((10000 * K * (1 + Real.log (n * K)) ^ 2) ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_pow_left₀ (by positivity)
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        have hsq : (L : ℝ) * L ≤ 4 * (1 + Real.log (n * K)) ^ 2 := by nlinarith
        have : (0 : ℝ) ≤ (1 + Real.log (n * K)) ^ 2 := by positivity
        nlinarith

/-- **Counting packed pairs by volume.** A family of points `(u a, v a)` which are pairwise
separated by `1` in some coordinate, and whose open unit cubes are mapped by an orthogonal map
`(O, O)` into the region `{D ≤ nK}`, has at most `(10000 K (1 + log (nK))²) ^ n` members. -/
theorem volume_count {n : ℕ} (hn : 0 < n) {α : Type} [Fintype α] (u v : α → Fin n → ℝ)
    (O : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (iso : ∀ z, ∑ i, (O z i) ^ 2 = ∑ i, (z i) ^ 2)
    (sep : ∀ a b, a ≠ b → (∃ i, 1 ≤ |u a i - u b i|) ∨ (∃ i, 1 ≤ |v a i - v b i|))
    (K : ℝ) (hk : 1 ≤ K)
    (bound : ∀ a z t, (∀ i, |z i - u a i| < 1 / 2) → (∀ i, |t i - v a i| < 1 / 2) →
      ∑ i, (1 + |O z i|) * (1 + |O t i|) ≤ (n : ℝ) * K) :
    (Fintype.card α : ℝ) ≤ (10000 * K * (1 + Real.log (n * K)) ^ 2) ^ n := by
  classical
  let Φ : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) := O.prodMap O
  have hdet : LinearMap.det Φ = 1 := by
    rw [LinearMap.det_prodMap]
    exact det_mul_self_of_iso O iso
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | ∑ i, (1 + |p.1 i|) * (1 + |p.2 i|) ≤ n * K}
  let C : α → Set ((Fin n → ℝ) × (Fin n → ℝ)) := fun a =>
    (Set.pi Set.univ fun i => Set.Ioo (u a i - 1 / 2) (u a i + 1 / 2)) ×ˢ
      (Set.pi Set.univ fun i => Set.Ioo (v a i - 1 / 2) (v a i + 1 / 2))
  have hmem : ∀ a p, p ∈ C a ↔
      (∀ i, |p.1 i - u a i| < 1 / 2) ∧ (∀ i, |p.2 i - v a i| < 1 / 2) := by
    intro a p
    simp only [C, Set.mem_prod, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left,
      abs_sub_lt_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨by linarith [(h1 i).2], by linarith [(h1 i).1]⟩,
        fun i => ⟨by linarith [(h2 i).2], by linarith [(h2 i).1]⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⟨by linarith [(h1 i).2], by linarith [(h1 i).1]⟩,
        fun i => ⟨by linarith [(h2 i).2], by linarith [(h2 i).1]⟩⟩
  have hCvol : ∀ a, volume (C a) = 1 := by
    intro a
    simp only [C]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ioo, Real.volume_pi_Ioo]
    have h1 : ∀ i, u a i + 1 / 2 - (u a i - 1 / 2) = 1 := fun i => by ring
    have h2 : ∀ i, v a i + 1 / 2 - (v a i - 1 / 2) = 1 := fun i => by ring
    simp only [h1, h2, ENNReal.ofReal_one, prod_const_one, mul_one]
  have hCmeas : ∀ a, MeasurableSet (C a) := fun a =>
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have hCdisj : Set.PairwiseDisjoint (↑(univ : Finset α)) C := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro p hpa hpb
    rw [hmem] at hpa hpb
    rcases sep a b hab with ⟨i, hi⟩ | ⟨i, hi⟩
    · have h1 := abs_lt.mp (hpa.1 i)
      have h2 := abs_lt.mp (hpb.1 i)
      have := abs_lt.mpr (⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩ :
        -1 < u a i - u b i ∧ u a i - u b i < 1)
      linarith
    · have h1 := abs_lt.mp (hpa.2 i)
      have h2 := abs_lt.mp (hpb.2 i)
      have := abs_lt.mpr (⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩ :
        -1 < v a i - v b i ∧ v a i - v b i < 1)
      linarith
  have hCsub : (⋃ a ∈ (univ : Finset α), C a) ⊆ Φ ⁻¹' S := by
    intro p hp
    simp only [Set.mem_iUnion, exists_prop] at hp
    obtain ⟨a, -, hpa⟩ := hp
    rw [hmem] at hpa
    exact bound a p.1 p.2 hpa.1 hpa.2
  have hpre : volume (Φ ⁻¹' S) = volume S := by
    haveI : (volume : Measure ((Fin n → ℝ) × (Fin n → ℝ))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure volume volume
    rw [Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact one_ne_zero), hdet]
    simp
  have hcard : (Fintype.card α : ENNReal) ≤
      ENNReal.ofReal ((10000 * K * (1 + Real.log (n * K)) ^ 2) ^ n) :=
    calc (Fintype.card α : ENNReal) = ∑ a ∈ (univ : Finset α), volume (C a) := by
          simp [hCvol]
      _ = volume (⋃ a ∈ (univ : Finset α), C a) :=
          (measure_biUnion_finset hCdisj fun a _ => hCmeas a).symm
      _ ≤ volume (Φ ⁻¹' S) := measure_mono hCsub
      _ = volume S := hpre
      _ ≤ _ := volume_region_le hn K hk
  rw [← ENNReal.ofReal_natCast] at hcard
  have hpos : (0 : ℝ) ≤ (10000 * K * (1 + Real.log (n * K)) ^ 2) ^ n := by
    have : (0 : ℝ) ≤ K := by linarith
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp hcard

end FlatProducts
