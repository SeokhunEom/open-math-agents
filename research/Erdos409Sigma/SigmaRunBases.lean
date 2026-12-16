import SigmaRunColors

/-! Outside the marked transitions, the output bases of covered indices come from a list at most twice as long as the list of templates. Three consecutive bases recover the position. -/

namespace SigmaLong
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
open SigmaTurning (Run)
variable {N H B x y z i j k : ℕ} {Q A : ℕ → ℕ} {S : Finset ℕ}
variable {P : Finset Cell} {V : Finset ℕ}

lemma outputs (w : Run N H Q A) (h : ∀ i∈S,i<H ∧ (∃ p∈P,MatchAt B Q A p i) ∧
    ¬Tagged (2*B^2) N H Q A i) : (S.image (out Q)).card≤2*P.card := by
  let U := fun p => (S.filter (MatchAt B Q A p)).image (out Q)
  have a : S.image (out Q) ⊆ P.biUnion U := by
    intro z hz
    obtain ⟨i,g,rfl⟩ := mem_image.mp hz
    obtain ⟨p,b,v⟩ := (h i g).2.1
    exact mem_biUnion.mpr ⟨p,b,mem_image.mpr ⟨i,mem_filter.mpr ⟨g,v⟩,rfl⟩⟩
  rw [Nat.mul_comm]
  apply (card_le_card a).trans
  apply card_biUnion_le_card_mul
  intro p _
  apply two (p:=p) w
  intro i hi
  obtain ⟨g,v⟩ := mem_filter.mp hi
  exact ⟨(h i g).1,v,(h i g).2.2⟩

def Residues (H : ℕ) (Q : ℕ → ℕ) := ∀ i≤H,Q i%3=2

lemma recover (w : Run N H Q A) (p : Residues H Q) (r : i+2≤H) (s : j+2≤H)
    (e : Q i=Q j) (f : Q (i+1)=Q (j+1)) (g : Q (i+2)=Q (j+2)) : i=j := by
  have a := w.step j (by omega)
  have b := w.step (j+1) (by omega)
  have t := (w.row j (by omega)).size
  rw [←e,←f] at a
  rw [←f,←g] at b
  rw [←e] at t
  have m := w.row (i+1) (by omega)
  have n := w.row (i+2) r
  have y := w.row i (by omega)
  have z : A i=A j := SigmaShape.recover_unique y.lowQ m.lowQ n.lowQ m.primeQ (p _ (by omega))
    n.primeQ (p _ r) y.size t (w.step i (by omega)) (w.step (i+1) (by omega)) a b
  exact w.fresh (by omega) (by omega) (Prod.ext e z)

lemma triples (w : Run N H Q A) (p : Residues H Q)
    (h : ∀ i∈S,i+3≤H ∧ ∀ d≤2,out Q (i+d)∈V) : S.card≤V.card^3 := by
  let f := fun i => (Q (i+1),Q (i+2),Q (i+3))
  have b : S.image f ⊆ V ×ˢ V ×ˢ V := by
    intro z hz
    obtain ⟨i,g,rfl⟩ := mem_image.mp hz
    have y := (h i g).2
    exact mem_product.mpr ⟨y 0 (by decide),mem_product.mpr ⟨y 1 (by decide),y 2 (by decide)⟩⟩
  have e : (S.image f).card=S.card := by
    apply card_image_of_injOn
    intro i hi j hj g
    simp only [f,Prod.mk.injEq] at g
    exact Nat.add_right_cancel (recover w p (i:=i+1) (j:=j+1) (h i hi).1 (h j hj).1
      g.1 g.2.1 g.2.2)
  rw [←e]
  exact (card_le_card b).trans_eq (by rw [card_product,card_product];ring)

#print axioms outputs
#print axioms recover
#print axioms triples
end
end SigmaLong
