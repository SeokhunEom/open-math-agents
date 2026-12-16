import SigmaSharpPole

/-! In the indicated range the next square base is nonconstant along the cofactor direction. -/

namespace SigmaSharp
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
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}

lemma Patch.moving (f : Patch a q r b P Q) : P (variableAt u r)≠0 := by
  intro hr
  have ha : P (variableAt u a)=1 := f.basis.1
  have hq : P (variableAt u q)=0 := f.basis.2.1
  have vq : Q (variableAt u q)=1 := f.basis.2.2.2
  have w := congrArg P (SigmaBracketBound.step f.step)
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,ha,hq,hr,
    add_zero,zero_add,mul_zero,mul_one] at w
  let J := jac P Q (variableAt u r) (variableAt u b) (variableAt u q)
  have g : variableAt u r*J=variableAt u (SigmaThreeMin.phi ∘ q) := by
    rw [SigmaTwoPartials.phi_lift]
    unfold J jac
    rw [hq,vq]
    linear_combination w
  obtain ⟨nw,v⟩ := pole_size f.step g
  have x : variableAt u b ∈ belongs l a q := out_mem f.step (source_mem l a q true)
    (source_mem l a q false) f.next
  have y : variableAt u q ∈ belongs l a q := source_mem l a q false
  have h := (components f.step f.many f.free f.basis (mem_acl.mp x) (mem_acl.mp y)
    (nat_mem l b) (nat_mem l q) rfl nw).1
  obtain ⟨i,t,n,e,j,o⟩ := (f.step.and (v.and ((h (1/2) (by norm_num)).and
    (f.room.and ((rate_top l).eventually (eventually_gt_atTop 0)))))).exists
  have m : rate N i≤rate r i := log_le_nat t.src.scale t.dst.lq.le
  linarith only [m,n,e,j,o]

#print axioms Patch.moving
end
end SigmaSharp
