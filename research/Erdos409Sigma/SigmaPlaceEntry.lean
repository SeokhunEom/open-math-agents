import SigmaPlaceFamily

/-! Independence over the table field prevents any moving linear relation of bounded complexity. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open SigmaTables (exps coords)
open MvPolynomial
variable {I : Type} [Fintype I]

lemma nonvanishing {Y : ℕ → I → ℚ} {c : ℕ → I → ℚ}
    (h : LinearIndependent (lookup l plain) (fun t => liftQ u (fun i => Y i t)))
    (b : Small u N plain c) (p : ∀ᶠ i in u,c i≠0) :
    ∀ᶠ i in u,∑ t,c i t*Y i t≠0 := by
  by_contra g
  have e : ∀ᶠ i in u,∑ t,c i t*Y i t=0 := by
    simpa only [not_not] using Ultrafilter.eventually_not.mpr g
  let v : I → lookup l plain := fun t =>
    ⟨liftQ u (fun i => c i t),read_mk.mpr (b.map fun w => w t)⟩
  have r : ∑ t,v t • liftQ u (fun i => Y i t)=0 := by
    have w : liftQ u (∑ t,(fun i => c i t)*(fun i => Y i t))=0 :=
      mk_eq_zero.mpr (by simpa only [Finset.sum_apply,Pi.mul_apply] using e)
    rw [map_sum] at w
    simp only [map_mul] at w
    exact w
  have a : ∀ᶠ i in u,∀ t,c i t=0 := eventually_all.mpr fun t =>
    mk_eq_zero.mp (congrArg Subtype.val (Fintype.linearIndependent_iff.mp h v r t))
  obtain ⟨i,s,t⟩ := (p.and a).exists
  exact s (funext t)

def rowAux (v : Bool → ℕ → ℚ) (s : ℕ → ℚ) (j : Index d) :=
  (if j.1 then s else 1)*j.2.val.prod (fun b n => v b ^ n)

def entry (a q r d : ℕ) :=
  row (fun b => if b then (a:ℚ) else (q:ℚ)) (r:ℚ) d

lemma lift_entry (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) (j : Index d) :
    liftQ u (fun i => entry (a i) (q i) (r i) d j) =
      row (pair u a q) (variableAt u r) d j := by
  let v := fun (b : Bool) i => if b then (a i:ℚ) else (q i:ℚ)
  let s := fun i => (r i:ℚ)
  have e : ∀ b,liftQ u (v b)=pair u a q b := by intro b;cases b <;> rfl
  suffices h : (fun i => entry (a i) (q i) (r i) d j) = rowAux v s j from by
    rw [h]
    simp only [rowAux,map_mul,apply_ite (liftQ u),map_one,Finsupp.prod,map_prod,map_pow,e]
    rfl
  funext i
  simp only [entry,row,liftFamily,mon,rowAux,Pi.mul_apply,ite_apply,
    Pi.one_apply,Finsupp.prod,Finset.prod_apply,Pi.pow_apply,v,s]

#print axioms nonvanishing
#print axioms lift_entry
end
end SigmaPlace
