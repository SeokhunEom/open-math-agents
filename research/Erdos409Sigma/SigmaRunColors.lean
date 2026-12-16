import SigmaRunCount

/-! A common affine template for the coordinates of two transitions makes them affine images of one another. Each template has at most two unmarked output bases. -/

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

lemma join (u : Fit B x y) (v : Fit B x z) : Fit (2*B^2) y z := by
  obtain ⟨c,d,e,hc,hd,pc,pd,pe,eq⟩ := u
  obtain ⟨f,g,h,hf,hg,pf,pg,ph,eq'⟩ := v
  refine ⟨f*d,c*g,c*h-f*e,mul_ne_zero hf hd,mul_ne_zero hc hg,?_,?_,?_,?_⟩
  · rw [Int.natAbs_mul,pow_two]
    exact (Nat.mul_le_mul pf pd).trans (by omega)
  · rw [Int.natAbs_mul,pow_two]
    exact (Nat.mul_le_mul pc pg).trans (by omega)
  · apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,pow_two,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul pc ph) (Nat.mul_le_mul pf pe)
  linear_combination c*eq'-f*eq

abbrev Cell := ℕ × ℕ × ℕ × ℕ

def MatchAt (B : ℕ) (Q A : ℕ → ℕ) (p : Cell) (i : ℕ) :=
  Fit B p.1 (Q i) ∧ Fit B p.2.1 (A i) ∧ Fit B p.2.2.1 (Q (i+1)) ∧ Fit B p.2.2.2 (A (i+1))

def out (Q : ℕ → ℕ) (i : ℕ) := Q (i+1)

lemma reflected {p : Cell} (w : Run N H Q A) (h : j<H)
    (t : MatchAt B Q A p i) (v : MatchAt B Q A p j) :
    Copy (2*B^2) N (Q i) (A i) (Q (i+1)) (A (i+1)) (out Q j) :=
  ⟨(w.row _ h).lowQ,(w.row _ h).primeQ,_,_,_,w.step _ h,join t.1 v.1,
    join t.2.1 v.2.1,join t.2.2.1 v.2.2.1,join t.2.2.2 v.2.2.2⟩

lemma two {p : Cell} (w : Run N H Q A) (h : ∀ i∈S,i<H ∧ MatchAt B Q A p i ∧
    ¬Tagged (2*B^2) N H Q A i) : (S.image (out Q)).card≤2 := by
  by_contra! t
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp t
  obtain ⟨i,a,rfl⟩ := mem_image.mp hx
  obtain ⟨j,b,rfl⟩ := mem_image.mp hy
  obtain ⟨k,c,rfl⟩ := mem_image.mp hz
  exact (h _ a).2.2 ⟨(h _ a).1,_,_,xy,xz,yz,
    reflected w (h _ b).1 (h _ a).2.1 (h _ b).2.1,reflected w (h _ c).1 (h _ a).2.1 (h _ c).2.1⟩

#print axioms join
#print axioms reflected
#print axioms two
end
end SigmaLong
