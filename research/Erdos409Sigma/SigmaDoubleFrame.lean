import SigmaDoubleBlocks

/-! Compute the logarithmic determinant for all menus from the first derivatives within each row. -/

namespace SigmaDouble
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
variable {A I F : Type} [Field F] [CharZero F] [Fintype A] [Fintype I]
variable {s : A → F} {x : Columns A I → F} {d : Columns A I → Derivation ℚ F F}
variable {a q w b r X Y z : I → F} {M : F}

def vars (s : A → F) (a q : I → F) : Columns A I → F :=
  Sum.elim s (fun p => ![a p.1,q p.1] p.2)

abbrev along (d : Columns A I → Derivation ℚ F F) (i : I) (j : Fin 2) :=
  d (.inr (i,j))

structure Frame (s : A → F) (M : F) (a q w b r X Y z : I → F)
    (d : Columns A I → Derivation ℚ F F) : Prop where
  coordinates : Coordinates (vars s a q) d
  shift : ∀ i,along d i 0 (w i)=1/M
  image : ∀ i,along d i 0 (b i*(r i)^2)=(q i)^2+q i+1
  probe : ∀ i,along d i 0 (X i)*along d i 1 (Y i)-along d i 0 (Y i)*along d i 1 (X i)=z i/r i
  independent : ∀ i j,i≠j → ∀ k m l,
    along d i k (row (a j) (q j) (w j) (b j) (r j) (X j) (Y j) m l)=0

variable (h : Frame s M a q w b r X Y z d)
include h
omit [Fintype A] [Fintype I] in
lemma Frame.block (i : I) (t : Mode) :
    area (along d i) (row (a i) (q i) (w i) (b i) (r i) (X i) (Y i) t)=
    factor M (q i) (r i) (z i) t := by
  have p : along d i 0 (a i)=1 := by
    simpa [vars] using h.coordinates.dual (.inr (i,0)) (.inr (i,0))
  have u : along d i 0 (q i)=0 := by
    simpa [vars] using h.coordinates.dual (.inr (i,0)) (.inr (i,1))
  have v : along d i 1 (q i)=1 := by
    simpa [vars] using h.coordinates.dual (.inr (i,1)) (.inr (i,1))
  cases t <;> simp only [area,row,factor,Matrix.cons_val_zero,Matrix.cons_val_one,p,u,v,
    h.shift,h.image,h.probe,mul_one,zero_mul,sub_zero]

lemma Frame.formula (t : I → Mode) :
    logdet d (menu s a q w b r X Y t) = density M s a q w b r X Y z t := by
  have f := separate h.coordinates (s:=s) (fun _ => rfl)
    (fun i => row (a i) (q i) (w i) (b i) (r i) (X i) (Y i)) h.independent t
  unfold logdet menu
  rw [f]
  change (∏ i,area (along d i) (row (a i) (q i) (w i) (b i) (r i) (X i) (Y i) (t i))) / _ = _
  simp only [h.block,join,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.prod_prod_type,density,volume,jaclog,prod_div_distrib]
  ring

#print axioms Frame.block
#print axioms Frame.formula
end
end SigmaDouble
