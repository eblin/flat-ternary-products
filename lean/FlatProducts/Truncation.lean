import FlatProducts.Bounds
import Mathlib.Data.Finset.Prod

namespace FlatProducts
open Finset

variable {m n : ℕ}

private def takeWord (h : n ≤ m) (a : Word m) : Word n :=
  fun i => a (Fin.castLE h i)

private def dropWord (n : ℕ) (a : Word m) : Word (m-n) :=
  fun i => a ⟨n + i.val, by omega⟩

private theorem recover (h : n ≤ m) {a b : Word m} (h₁ : takeWord h a = takeWord h b)
    (h₂ : dropWord n a = dropWord n b) : a = b := by
  funext i
  by_cases hi : i.val < n
  · exact congrFun h₁ ⟨i.val, hi⟩
  · simpa [dropWord, Nat.add_sub_of_le (show n ≤ i.val by omega)] using
      congrFun h₂ ⟨i.val-n, by omega⟩

private theorem coeff_take (h : n ≤ m) (a : Word m) {i : ℕ} (hi : i < n) :
    coeff (takeWord h a) i = coeff a i := by
  simp [coeff, takeWord, hi, hi.trans_le h, Fin.castLE]

theorem truncation (h : n ≤ m) : T m ≤ 9 ^ (m-n) * T n := by
  classical
  let splitPair : Pair m → Pair (m-n) × Pair n := fun p =>
    ((dropWord n p.1, dropWord n p.2), (takeWord h p.1, takeWord h p.2))
  have inj : Function.Injective splitPair := by
    intro p q hp
    simp only [splitPair, Prod.mk.injEq] at hp
    exact Prod.ext (recover h hp.2.1 hp.1.1) (recover h hp.2.2 hp.1.2)
  have keep (p : Pair m) (hp : truncFlat p) : truncFlat (splitPair p).2 := by
    intro k hk
    have e : conv (takeWord h p.1) (takeWord h p.2) k = conv p.1 p.2 k := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [coeff_take h _ (by omega), coeff_take h _ (by omega)]
    change flat (conv (takeWord h p.1) (takeWord h p.2) k)
    rw [e]
    exact hp k (by omega)
  have hc : (univ : Finset (Pair (m-n))).card = 9 ^ (m-n) := by
    rw [card_univ, Fintype.card_prod, word_card, ← mul_pow]
    rfl
  unfold T count
  rw [← hc, ← card_product]
  apply card_le_card_of_injOn splitPair _ inj.injOn
  intro p hp
  exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, keep p (mem_filter.mp hp).2⟩⟩

end FlatProducts
