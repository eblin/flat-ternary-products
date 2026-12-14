import FlatProducts.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

namespace FlatProducts
open Finset

variable {m : ℕ}

theorem coeff_flat (a : Word m) (i : ℕ) : flat (coeff a i) := by
  unfold coeff
  split
  · exact mem_Icc.mp (Subtype.property _)
  · unfold flat; decide

theorem word_ext {a b : Word m} (h : ∀ i < m, coeff a i = coeff b i) : a = b := by
  funext i
  exact Subtype.ext (by simpa [coeff, i.isLt] using h i i.isLt)

theorem word_card (m : ℕ) : Fintype.card (Word m) = 3 ^ m := by
  have hd : Fintype.card Digit = 3 := by decide
  simp [Word, hd]

theorem count_mono {α : Type} [Fintype α] {P Q : α → Prop}
    (h : ∀ a, P a → Q a) : count P ≤ count Q := by
  classical
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩

theorem count_lower {α β : Type} [Fintype α] [Fintype β] {P : β → Prop}
    (f : α → β) (inj : Function.Injective f) (h : ∀ a, P (f a)) :
    Fintype.card α ≤ count P := by
  classical
  unfold count
  rw [← card_univ, ← card_image_of_injective univ inj]
  apply card_le_card
  intro b hb
  obtain ⟨a, _, rfl⟩ := mem_image.mp hb
  exact mem_filter.mpr ⟨mem_univ _, h a⟩

theorem full_trunc (p : Pair m) (h : fullFlat p) : truncFlat p :=
  fun k hk => h k (by omega)

theorem B_le_V (m : ℕ) : B m ≤ V m :=
  count_mono fun p h => ⟨h.1, full_trunc p h.2⟩

theorem B_le_F (m : ℕ) : B m ≤ F m := count_mono fun _ h => h.2
theorem V_le_T (m : ℕ) : V m ≤ T m := count_mono fun _ h => h.2
theorem F_le_T (m : ℕ) : F m ≤ T m := count_mono full_trunc

def oneWord (m : ℕ) : Word m := fun i =>
  if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem full_one (a : Word m) : fullFlat (a, oneWord m) := by
  intro k hk
  have hm : 0 < m := by omega
  unfold conv
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simpa [coeff, hm, oneWord] using coeff_flat a k
  · intro i _ hi
    simp [coeff, oneWord, hi]

theorem F_lower (m : ℕ) : 3 ^ m ≤ F m := by
  rw [← word_card]
  exact count_lower (fun a => (a, oneWord m)) (fun _ _ h => congrArg Prod.fst h) full_one

theorem B_lower (n : ℕ) : 3 ^ n ≤ B (n+1) := by
  rw [← word_card]
  let extend : Word n → Word (n+1) := fun a => Fin.cons (⟨1, by decide⟩ : Digit) a
  apply count_lower (fun a => (extend a, oneWord (n+1)))
  · intro a b h
    have he : extend a = extend b := congrArg Prod.fst h
    funext i
    simpa [extend] using congrFun he i.succ
  · intro a
    exact ⟨⟨by simp [unitWord, coeff, extend], by simp [unitWord, coeff, oneWord]⟩,
      full_one _⟩

end FlatProducts
