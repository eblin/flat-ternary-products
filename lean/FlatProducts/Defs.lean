import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

namespace FlatProducts

abbrev Digit := ↥(Finset.Icc (-1 : ℤ) 1)
abbrev Word (m : ℕ) := Fin m → Digit
abbrev Pair (m : ℕ) := Word m × Word m

def flat (x : ℤ) : Prop := -1 ≤ x ∧ x ≤ 1

variable {m : ℕ}

/-- Coefficients outside the word are zero. -/
def coeff (a : Word m) (i : ℕ) : ℤ := if h : i < m then a ⟨i,h⟩ else 0

def conv (a b : Word m) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), coeff b i * coeff a (k - i)

def unitWord (a : Word m) : Prop := coeff a 0 = 1
def normalized (p : Pair m) : Prop := unitWord p.1 ∧ unitWord p.2
def truncFlat (p : Pair m) : Prop := ∀ k < m, flat (conv p.1 p.2 k)
def fullFlat (p : Pair m) : Prop := ∀ k < 2 * m - 1, flat (conv p.1 p.2 k)

open scoped Classical in
noncomputable def count {α : Type} [Fintype α] (P : α → Prop) : ℕ :=
  (Finset.univ.filter P).card

noncomputable def T (m : ℕ) := count (@truncFlat m)
noncomputable def F (m : ℕ) := count (@fullFlat m)
noncomputable def V (m : ℕ) := count (fun p : Pair m => normalized p ∧ truncFlat p)
noncomputable def B (m : ℕ) := count (fun p : Pair m => normalized p ∧ fullFlat p)
noncomputable def partners (a : Word m) :=
  count (fun b : Word m => unitWord b ∧ truncFlat (a,b))

end FlatProducts
