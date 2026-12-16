import SigmaStripLoss

/-! Two new entries over each of two anchor fields. A derivative that lies in both extensions belongs to the common triple. -/

namespace SigmaStrip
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
variable {E I J : Type} [Field E] [CharZero E]
variable {x : I → E} {y : J → E} {q a m n t : E}

abbrev two (x : I → E) (q a : E) := extend (extend x q) a

structure Free (x : I → E) (q a : E) : Prop where
  left : q∉Hull x
  right : a∉Hull (extend x q)

lemma Free.ai (p : Free x q a) (h : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (two x q a) := grows (grows h p.left) p.right

lemma Free.restrict (p : Free x q a) (s : Hull y≤ Hull x) : Free y q a :=
  ⟨fun h => p.left (s h),fun h => p.right
    (add_le (s.trans inc) (axis (extend x q) (.inr ())) h)⟩

lemma early : Hull x≤ Hull (two x q a) := inc.trans inc
lemma first : q∈Hull (two x q a) := inc (axis (extend x q) (.inr ()))
lemma last : a∈Hull (two x q a) := axis (two x q a) (.inr ())

lemma both (s : Hull x≤ Hull y) (b : q∈Hull y) (c : a∈Hull y) :
    Hull (two x q a)≤ Hull y := add_le (add_le s b) c

lemma Free.interchange [Fintype I] (p : Free x m n) (r : Free (two x m n) q a)
    (h : AlgebraicIndependent ℚ x) : Free (two x q a) m n := by
  have ai := r.ai (p.ai h)
  let Y := two x q a
  have limit (u : E) (hm : m∈Hull (extend Y u)) (hn : n∈Hull (extend Y u)) : False := by
    have b : Hull (two (two x m n) q a)≤ Hull (extend Y u) :=
      both (both (early.trans inc) hm hn) (inc first) (inc last)
    have d := dimension ai (y:=extend Y u) (fun i => b (axis _ i))
    simp only [Fintype.card_sum,Fintype.card_unit] at d
    omega
  exact ⟨fun b => limit n (inc b) (axis (extend Y n) (.inr ())),
    fun c => limit m (axis (extend Y m) (.inr ())) c⟩

theorem meet_pair [Fintype I] {v : I → E} (p : AlgebraicIndependent ℚ v)
    (b : Hull v≤ Hull y) (c : Hull v≤ Hull (two x q a))
    (w : Free y m n) (hm : m∈Hull x) (hn : n∈Hull x)
    (ty : t∈Hull y) (tx : t∈Hull (two x q a)) : t∈Hull v := by
  by_contra e
  have f := (w.restrict (add_le b ty)).ai (grows p e)
  have k : Hull (two (extend v t) m n)≤ Hull (two x q a) :=
    both (add_le c tx) (early hm) (early hn)
  have d := dimension f (y:=two x q a) (fun i => k (axis _ i))
  simp only [Fintype.card_sum,Fintype.card_unit] at d
  omega

#print axioms Free.ai
#print axioms Free.restrict
#print axioms early
#print axioms first
#print axioms last
#print axioms both
#print axioms Free.interchange
#print axioms meet_pair
end
end SigmaStrip
