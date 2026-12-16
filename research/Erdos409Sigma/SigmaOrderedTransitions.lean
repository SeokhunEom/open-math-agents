import SigmaOrderedBasis

/-! Recover all cofactors from an arbitrary chronologically selected set, and keep the entering state fixed in every selected column. -/

namespace SigmaOrdered
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaSaving (join Axis)
variable {A I J E : Type}
variable [Field E] [CharZero E] [LinearOrder A] [LinearOrder I] [LinearOrder J]
variable [Fintype A] [Fintype I] [Fintype J]
variable {s : A → E} {X : I → E} {q a : J → E} {W : Set (Index A I J)}
variable {d : Idx W → Derivation ℚ E E}
open SigmaSaving (Flow)
open SigmaRank (nextVal)

lemma cofactors (w : W = keep (read s X q)) (f : Flow X q a) (j : J) :
    a j ∈ Hull (frame s X q W) := by
  have b : dSpan ℚ (Set.range (join s X q)) ≤ dSpan ℚ (Set.range (frame s X q W)) := by
    apply dSpan_le_iff.mpr
    rintro _ ⟨p|i|j,rfl⟩
    · exact contains w (par p)
    · exact contains w (root i)
    exact contains w (step j)
  exact mem_dSpan.mp (b (mem_dSpan.mpr (f.mem s j)))

omit [Fintype A] [Fintype I] [LinearOrder A] [LinearOrder I] in
lemma frozen (f : Flow X q a) (δ : Derivation ℚ E E) (i : J)
    (r : ∀ t,δ (X t) = 0) (c : ∀ j,j < i → δ (q j) = 0)
    (j : J) (l : j ≤ i) : δ (a j * q j^2) = 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases f.prev j with ⟨t,b⟩|⟨k,b,m⟩
    · rw [b,r]
    rw [m,SigmaRank.next_diff _ (f.qnz k) (f.anz k) (ih k b (b.le.trans l))]
    simp only [SigmaRank.ld,c k (b.trans_le l),zero_div,mul_zero]

lemma fixed (w : W = keep (read s X q)) (f : Flow X q a)
    (h : Coordinates (frame s X q W) d) (i j : ↥(Steps W)) (l : j ≤ i) :
    d (.inr (.inr i)) (a j.val * q j.val^2) = 0 := by
  apply frozen f _ i.val _ _ j.val l
  · intro r
    exact precedes w h (.inr (.inr i)) (j:=root r)
      (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr ..))
  intro t b
  exact precedes w h (.inr (.inr i)) (j:=step t)
    (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr b))

lemma translated (w : W = keep (read s X q)) (h : Coordinates (frame s X q W) d)
    (p : A) (i j : ↥(Roots W)) :
    d (.inr (.inl i)) (X j.val - s p) = if i = j then 1 else 0 := by
  have b : d (.inr (.inl i)) (s p) = 0 :=
    precedes w h (.inr (.inl i)) (j:=par p) (Sum.Lex.inl_lt_inr ..)
  rw [map_sub,b,sub_zero]
  by_cases c : i = j <;> simpa only [c,↓reduceIte,slice] using SigmaSaving.initial_dual h i j

#print axioms cofactors
#print axioms frozen
#print axioms fixed
#print axioms translated
end
end SigmaOrdered
