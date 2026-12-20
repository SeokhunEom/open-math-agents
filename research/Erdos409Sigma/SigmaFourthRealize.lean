import SigmaFourthLines
import SigmaFourthFrame

/-! Realize a fourth-power frame over the shared parameter field. -/

namespace SigmaFourth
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
open SigmaDouble
variable {A I F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
variable {s : A → F} {d : Columns A I → Derivation ℚ F F} {a q : I → F}
variable {T : Set E} {P Q : Derivation ℚ E E} {X Y Z R : E}
variable {i j : I} {k : Fin 2} {φ : E →+* F}
variable {M B C : F} {w b r : I → F}

variable {f : I → E →+* F} {x y z : I → F}

theorem make_frame (c : Coordinates (vars s a q) d) (h : Lines s M B C a q w b r)
    (m : ∀ j,Match s (a j) (q j) (f j) T P Q)
    (p : X ∈ closureOf T) (t : Y ∈ closureOf T)
    (g : Z=R*(P X*Q Y-Q X*P Y)) (n : R≠0)
    (ex : ∀ i,x i=f i X) (ey : ∀ i,y i=f i Y)
    (er : ∀ i,r i=f i R) (ez : ∀ i,z i=f i Z) :
    Frame s M a q w b r x y z d := by
  refine ⟨c,?_,?_,?_,?_⟩
  · intro i
    rw [h.affine c,along_a c,along_q c]
    simp
  · intro i
    rw [h.after (d:=d) _ _ _ (by simp [along_q c]),along_a c]
    simp
  · intro i
    obtain ⟨u,v⟩ := (m i).axes c p
    obtain ⟨j,k⟩ := (m i).axes c t
    rw [ex,ey,ez,er,u,v,j,k,g,map_mul,map_sub,map_mul,map_mul,mul_comm (f i R),
      mul_div_cancel_right₀ _ ((map_ne_zero_iff (f i) (f i).injective).mpr n)]
    ring
  intro i j ij k u l
  have u₁ : along d i k (a j)=0 := by simp [along_a c,ij]
  have u₂ : along d i k (q j)=0 := by simp [along_q c,ij]
  have u₃ : along d i k (w j)=0 := by rw [h.affine c,u₁,u₂];ring
  have u₄ : along d i k (b j*(r j)^2)=0 := by rw [h.after (d:=d) _ _ _ u₂,u₁,mul_zero]
  have u₅ : along d i k (x j)=0 := by rw [ex];exact (m j).off c ij k p
  have u₆ : along d i k (y j)=0 := by rw [ey];exact (m j).off c ij k t
  revert l
  rw [Fin.forall_fin_two]
  cases u <;> constructor <;> assumption

#print axioms make_frame
end
end SigmaFourth
