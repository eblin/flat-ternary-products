import FlatProducts.MinPartners

namespace FlatProducts
open Finset

/-- A second minimizer, distinct from both a*(x) and a*(-x). -/
def otherMinimizer : Word 8 := fun i =>
  if i.val = 1 ∨ i.val = 2 then ⟨-1, by decide⟩ else ⟨1, by decide⟩

private theorem constraints (b : Word 8) (hb : unitWord b)
    (h : truncFlat (otherMinimizer, b)) :
    (∀ i, 0 < i → i < 6 → coeff b i = 0) ∧
    coeff b 7 ≤ coeff b 6 ∧ coeff b 6 ≤ 0 := by
  have h₀ : coeff b 0 = 1 := hb
  have eq (k : ℕ) (hk : k < 8) : flat (conv otherMinimizer b k) := h k hk
  have h₁ := eq 1 (by decide)
  have h₂ := eq 2 (by decide)
  have h₃ := eq 3 (by decide)
  have h₄ := eq 4 (by decide)
  have h₅ := eq 5 (by decide)
  have h₆ := eq 6 (by decide)
  have h₇ := eq 7 (by decide)
  have d₁ := coeff_flat b 1
  have d₂ := coeff_flat b 2
  have d₃ := coeff_flat b 3
  have d₄ := coeff_flat b 4
  have d₅ := coeff_flat b 5
  have d₆ := coeff_flat b 6
  have d₇ := coeff_flat b 7
  have ev (i : ℕ) : coeff otherMinimizer i =
      if i < 8 then (if i = 1 ∨ i = 2 then (-1 : ℤ) else 1) else 0 := by
    unfold coeff otherMinimizer
    split_ifs <;> rfl
  norm_num [flat, conv, sum_range_succ, ev, h₀] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  unfold flat at d₁ d₂ d₃ d₄ d₅ d₆ d₇
  have hz : coeff b 1 = 0 ∧ coeff b 2 = 0 ∧ coeff b 3 = 0 ∧ coeff b 4 = 0 ∧
      coeff b 5 = 0 ∧ coeff b 7 ≤ coeff b 6 ∧ coeff b 6 ≤ 0 := by omega
  refine ⟨?_, hz.2.2.2.2.2⟩
  intro i hi hi'
  interval_cases i <;> omega

private theorem valid {α : Type} [Fintype α] {P : α → Prop} {dec : DecidablePred P} {a : α}
    (h : a ∈ (↑(@filter _ P dec univ) : Set α)) : P a :=
  (mem_filter.mp (mem_coe.mp h)).2

/-- Substitution x ↦ -x negates exactly the odd-indexed coefficients. -/
def reflectWord {m : ℕ} (a : Word m) : Word m := fun i =>
  if i.val % 2 = 0 then a i else
    ⟨-(a i : ℤ), by
      have := mem_Icc.mp (a i).property
      exact mem_Icc.mpr (by omega)⟩

theorem nonunique_minimum :
    unitWord otherMinimizer ∧ partners otherMinimizer = 3 ∧
    otherMinimizer ≠ extremal 8 ∧ otherMinimizer ≠ reflectWord (extremal 8) := by
  classical
  have hu : unitWord otherMinimizer := rfl
  have direct : coeff otherMinimizer 3 ≠ coeff (extremal 8) 3 := by decide
  have reflected : coeff otherMinimizer 1 ≠ coeff (reflectWord (extremal 8)) 1 := by decide
  refine ⟨hu, le_antisymm ?_ (partners_lower (by decide) _ hu),
    fun e => direct (congrArg (fun a => coeff a 3) e),
    fun e => reflected (congrArg (fun a => coeff a 1) e)⟩
  let code (b : Word 8) := coeff b 6 + coeff b 7
  have hc : (Icc (-2 : ℤ) 0).card = 3 := by decide
  rw [← hc]
  unfold partners count
  apply card_le_card_of_injOn code
  · intro b hb
    obtain ⟨h₀, h⟩ := valid hb
    obtain ⟨_, h₁, h₂⟩ := constraints b h₀ h
    have := (coeff_flat b 7).1
    apply mem_coe.mpr
    apply mem_Icc.mpr
    unfold code
    omega
  intro b hb c hc' he
  obtain ⟨hb₀, h⟩ := valid hb
  obtain ⟨hc₀, h'⟩ := valid hc'
  obtain ⟨zb, b₁, b₂⟩ := constraints b hb₀ h
  obtain ⟨zc, c₁, c₂⟩ := constraints c hc₀ h'
  have lb := (coeff_flat b 7).1
  have lc := (coeff_flat c 7).1
  unfold code at he
  apply word_ext
  intro i hi
  by_cases hz : i = 0
  · subst i; exact Eq.trans hb₀ (Eq.symm hc₀)
  by_cases hl : i < 6
  · rw [zb i (by omega) hl, zc i (by omega) hl]
  interval_cases i <;> omega

end FlatProducts
