import FlatProducts.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FlatProducts
open Finset
variable {m : ℕ}

private def tailWord (m : ℕ) (x y : Digit) : Word m := fun i =>
  if i.val = 0 then ⟨1, by decide⟩ else if i.val = m-2 then x
  else if i.val = m-1 then y else ⟨0, by decide⟩

private theorem tail_coeff (hm : 3 ≤ m) (x y : Digit) {i : ℕ} (hi : i < m) :
    coeff (tailWord m x y) i =
    (if i = 0 then 1 else 0) + (if i = m-2 then (x : ℤ) else 0) +
      (if i = m-1 then (y : ℤ) else 0) := by
  simp only [coeff, dif_pos hi, tailWord]
  split_ifs <;> simp_all <;> omega

private theorem tail_valid (hm : 3 ≤ m) (a : Word m) (ha : unitWord a) (x y : Digit)
    (hx : flat (coeff a (m-2) + x))
    (hy : flat (coeff a (m-1) + x * coeff a 1 + y)) :
    unitWord (tailWord m x y) ∧ truncFlat (a, tailWord m x y) := by
  unfold unitWord at *
  constructor
  · simp [coeff, tailWord, show 0 < m by omega]
  intro k hk
  change flat (conv a (tailWord m x y) k)
  unfold conv
  have hsum := sum_congr (s₁ := range (k+1)) rfl (fun i hi =>
    congrArg (fun z : ℤ => z * coeff a (k-i)) (tail_coeff hm x y
      (show i < m by have := mem_range.mp hi; omega)))
  rw [hsum]
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
  by_cases h : k = m-1
  · subst k
    simpa [show m-2 < m-1+1 by omega, show m-1-(m-2) = 1 by omega, ha] using hy
  by_cases h' : k = m-2
  · subst k
    simpa [show ¬ m-1 < m-2+1 by omega, ha] using hx
  simpa [show ¬ m-1 < k+1 by omega, show ¬ m-2 < k+1 by omega] using coeff_flat a k

private def adjust (z : ℤ) : Digit :=
  if z < 0 then ⟨1, by decide⟩ else ⟨-1, by decide⟩

private theorem adjusted (z : ℤ) (h : -2 ≤ z ∧ z ≤ 2) : flat (z + adjust z) := by
  unfold flat adjust
  split <;> simp <;> omega

private theorem nonzero (z : ℤ) : (adjust z : ℤ) ≠ 0 := by
  unfold adjust
  split <;> decide

private theorem set_lower {α : Type} [Fintype α] {P : α → Prop} (s : Finset α)
    (h : ∀ a ∈ s, P a) : s.card ≤ count P := by
  classical
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, h a ha⟩

theorem partners_lower (hm : 3 ≤ m) (a : Word m) (ha : unitWord a) : 3 ≤ partners a := by
  classical
  let o : Digit := ⟨0, by decide⟩
  let x := adjust (coeff a (m-2))
  let y := adjust (coeff a (m-1))
  let z := adjust (coeff a (m-1) + x * coeff a 1)
  have h₁ := coeff_flat a (m-2)
  have h₂ := coeff_flat a (m-1)
  have h₃ := coeff_flat a 1
  unfold flat at h₁ h₂ h₃
  have ho : (o : ℤ) = 0 := rfl
  have hx : (x : ℤ) ≠ 0 := nonzero _
  have hy : (y : ℤ) ≠ 0 := nonzero _
  have hxy : -2 ≤ coeff a (m-1) + x * coeff a 1 ∧ coeff a (m-1) + x * coeff a 1 ≤ 2 := by
    unfold x adjust
    split <;> simp <;> omega
  let s : Finset (Word m) := {tailWord m o o, tailWord m o y, tailWord m x z}
  have diff : ∀ b c d e : Digit, tailWord m b c = tailWord m d e →
      (b : ℤ) = d ∧ (c : ℤ) = e := by
    intro b c d e h
    have f := congrArg (fun w => coeff w (m-2)) h
    have g := congrArg (fun w => coeff w (m-1)) h
    simp only [tail_coeff hm _ _ (show m-2 < m by omega),
      tail_coeff hm _ _ (show m-1 < m by omega)] at f g
    split_ifs at f g <;> omega
  have hs : s.card = 3 := by
    have h₄ : tailWord m o o ≠ tailWord m o y := fun h => hy ((diff _ _ _ _ h).2.symm.trans ho)
    have h₅ : ∀ t, tailWord m o t ≠ tailWord m x z :=
      fun _ h => hx ((diff _ _ _ _ h).1.symm.trans ho)
    simp [s, h₄, h₅]
  rw [← hs]
  apply set_lower
  intro b hb
  simp only [s, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · apply tail_valid hm a ha <;> simp [ho, coeff_flat]
  · apply tail_valid hm a ha
    · simp [ho, coeff_flat]
    · simp only [ho, zero_mul, add_zero]
      exact adjusted _ (by omega)
  · exact tail_valid hm a ha x z (adjusted _ (by omega)) (adjusted _ hxy)

/-- The polynomial with constant term one and all other coefficients minus one. -/
def extremal (m : ℕ) : Word m := fun i =>
  if i.val = 0 then ⟨1, by decide⟩ else ⟨-1, by decide⟩

private def partialSum (b : Word m) (k : ℕ) := ∑ i ∈ range k, coeff b i

private theorem step (b : Word m) (k : ℕ) :
    partialSum b (k+1) = partialSum b k + coeff b k := sum_range_succ _ _

private theorem extremal_conv (b : Word m) {k : ℕ} (hk : k < m) :
    conv (extremal m) b k = coeff b k - partialSum b k := by
  unfold conv partialSum
  rw [sum_range_succ]
  have h : ∀ i ∈ range k, coeff b i * coeff (extremal m) (k-i) = -coeff b i := by
    intro i hi
    have := mem_range.mp hi
    simp [coeff, extremal, show k-i < m by omega, show k-i ≠ 0 by omega]
  rw [sum_congr rfl h, sum_neg_distrib, Nat.sub_self]
  have he : coeff (extremal m) 0 = 1 := by simp [coeff, extremal, show 0 < m by omega]
  rw [he, mul_one]
  omega

/-- A partial sum of two forces the next digit to be one. A sum of three
    makes the next coefficient impossible, so growth can only occur at the end. -/
private theorem shape (hm : 3 ≤ m) (b : Word m) (hb : unitWord b)
    (h : truncFlat (extremal m, b)) :
    (∀ i, 0 < i → i < m-2 → coeff b i = 0) ∧
    0 ≤ coeff b (m-2) ∧ coeff b (m-2) ≤ coeff b (m-1) := by
  have bound (k : ℕ) (hk : k < m) : partialSum b k ≤ coeff b k + 1 ∧ coeff b k ≤ 1 := by
    have hc : flat (conv (extremal m) b k) := h k hk
    rw [extremal_conv b hk] at hc
    unfold flat at hc
    exact ⟨by omega, (coeff_flat b k).2⟩
  have stable (k : ℕ) (hk : 0 < k) (hk' : k ≤ m-2) : partialSum b k = 1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k = 0
      · subst k
        simpa [partialSum] using (show coeff b 0 = 1 from hb)
      have prev := ih (by omega) (by omega)
      have b₀ := bound k (by omega)
      have b₁ := bound (k+1) (by omega)
      have b₂ := bound (k+1+1) (by omega)
      rw [step, step] at b₂
      rw [step] at b₁ ⊢
      omega
  constructor
  · intro i hi hi'
    have e := stable (i+1) (by omega) (by omega)
    rw [step, stable i hi (by omega)] at e
    omega
  have h₁ := bound (m-2) (by omega)
  have h₂ := bound (m-1) (by omega)
  have e := step b (m-2)
  rw [show m-2+1 = m-1 by omega] at e
  have := stable (m-2) (by omega) le_rfl
  omega

private theorem count_upper {α : Type} [Fintype α] {P : α → Prop} (s : Finset α)
    (h : ∀ a, P a → a ∈ s) : count P ≤ s.card := by
  classical
  apply card_le_card
  exact fun a ha => h a (mem_filter.mp ha).2

theorem minimum_partners (hm : 3 ≤ m) :
    unitWord (extremal m) ∧ partners (extremal m) = 3 ∧
      ∀ a : Word m, unitWord a → 3 ≤ partners a := by
  classical
  have he : unitWord (extremal m) := by simp [unitWord, coeff, extremal, show 0 < m by omega]
  refine ⟨he, le_antisymm ?_ (partners_lower hm _ he), partners_lower hm⟩
  let o : Digit := ⟨0, by decide⟩
  let u : Digit := ⟨1, by decide⟩
  refine le_trans (count_upper {tailWord m o o, tailWord m o u, tailWord m u u} ?_) ?_
  · intro b hb
    obtain ⟨hz, hx, hy⟩ := shape hm b hb.1 hb.2
    have ht := (coeff_flat b (m-1)).2
    have identify (x y : Digit) (h₁ : coeff b (m-2) = x) (h₂ : coeff b (m-1) = y) :
        b = tailWord m x y := by
      apply word_ext
      intro i hi
      rw [tail_coeff hm x y hi]
      have h₀ : coeff b 0 = 1 := hb.1
      by_cases h : i = 0
      · subst i; split_ifs <;> omega
      by_cases h' : i = m-2
      · subst i; split_ifs <;> omega
      by_cases h'' : i = m-1
      · subst i; split_ifs <;> omega
      rw [hz i (by omega) (by omega)]
      simp [h, h', h'']
    simp only [mem_insert, mem_singleton]
    have ho : (o : ℤ) = 0 := rfl
    have hu : (u : ℤ) = 1 := rfl
    by_cases h : coeff b (m-1) = 0
    · exact Or.inl (identify o o (by omega) (by omega))
    by_cases h' : coeff b (m-2) = 0
    · exact Or.inr (Or.inl (identify o u (by omega) (by omega)))
    exact Or.inr (Or.inr (identify u u (by omega) (by omega)))
  · exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (card_le_two))

end FlatProducts
