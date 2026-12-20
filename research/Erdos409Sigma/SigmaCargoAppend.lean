import SigmaCargoIndependence
import SigmaTallPropagation

/-! Keep the precise list of known generators when a free or marked coordinate is appended. -/

namespace SigmaCargo
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}

section
variable {A F : Type} (x : A → F) (s : F) (f : Fin n → A) (a : A)

def tack (f : Fin n → A) (a : A) : Fin (n+1) → A := Fin.snoc (α:=fun _ => A) f a

lemma last : tack f a (Fin.last n)=a := Fin.snoc_last (α:=fun _ => A) a f
lemma prev (i : Fin n) : tack f a i.castSucc=f i := Fin.snoc_castSucc (α:=fun _ => A) a f i

def seed := insert s (Set.range (x ∘ f))
def past (i : Fin n) := insert s ((x ∘ f) '' Set.Iio i)

lemma seed_tack : seed x s (tack f a) = insert (x a) (seed x s f) := by
  unfold seed
  rw [Set.insert_comm (x a)]
  congr 1
  ext t
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.lastCases with
    | last => exact .inl (congrArg x (last f a))
    | cast j => exact .inr ⟨j,congrArg x (prev f a j).symm⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨Fin.last n,congrArg x (last f a)⟩
  exact ⟨j.castSucc,congrArg x (prev f a j)⟩

lemma past_last : past x s (tack f a) (Fin.last n) = seed x s f := by
  unfold past seed
  congr 1
  ext t
  constructor
  · rintro ⟨i,h,rfl⟩
    cases i using Fin.lastCases with
    | last => exact (lt_irrefl (Fin.last n) h).elim
    | cast j => exact ⟨j,congrArg x (prev f a j).symm⟩
  rintro ⟨j,rfl⟩
  exact ⟨j.castSucc,Fin.castSucc_lt_last j,congrArg x (prev f a j)⟩

lemma past_prev (i : Fin n) : past x s (tack f a) i.castSucc = past x s f i := by
  unfold past
  congr 1
  ext t
  constructor
  · rintro ⟨j,h,rfl⟩
    cases j using Fin.lastCases with
    | last => exact ((Fin.castSucc_lt_last i).asymm h).elim
    | cast j => exact ⟨j,Fin.castSucc_lt_castSucc_iff.mp h,congrArg x (prev f a j).symm⟩
  rintro ⟨j,h,rfl⟩
  exact ⟨j.castSucc,Fin.castSucc_lt_castSucc_iff.mpr h,congrArg x (prev f a j)⟩

lemma count : (seed x s f).ncard ≤ n+1 := by
  apply le_trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  simpa only [Fintype.card_fin] using Nat.add_le_add_right (Fintype.card_range_le (x ∘ f)) 1
end

#print axioms seed_tack
#print axioms past_last
#print axioms past_prev
#print axioms count
end
end SigmaCargo
