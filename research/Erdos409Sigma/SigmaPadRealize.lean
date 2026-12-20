import SigmaPadLeft

/-! Realize the left inverse simultaneously at all matrix entries. -/

namespace SigmaPad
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables equation tensor)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}

def readP (P : I → Fin (m+1) → A p l) (t : ℕ) (i : I) := sample (row (P i)) t

omit [Fintype I] in
lemma left_at (P : I → Fin (m+1) → A p l) (J : ℕ → I → A p l) (i j : I)
    (h : (∑ n,res p l (P i n)*res p l (J n j))=if i=j then 1 else 0) :
    ∀ᶠ t in u,padicNorm p (err (readP P t) (raw J t) i j)<1 := by
  let c : A p l := if i=j then 1 else 0
  let r n := J (Fin.val (n:Fin (m+1))) j
  have a : res p l (form (P i) r-c)=0 := by
    rw [map_sub,form,map_sum,sub_eq_zero]
    simp only [map_mul,r,h,c,apply_ite (res p l),map_one,map_zero]
  have q : liftQ u (fun t => err (readP P t) (raw J t) i j)=(form (P i) r-c).val := by
    let e : ℕ → ℚ := fun _ => if i=j then 1 else 0
    have d : liftQ u e=c.val := by
      by_cases b : i=j
      · simp only [e,c,ite_eq_left b]
        exact map_one (liftQ u)
      simp only [e,c,ite_eq_right b]
      exact map_zero (liftQ u)
    exact (map_sub (liftQ u) (fun t => form (sample (row (P i)) t) (sample (row r) t)) e).trans
      (congrArg₂ (·-·) (form_sample (P i) r) d)
  simpa using (fades q).mp a _ (Light.zero p l)

theorem left (w : LinearIndependent (K p l) (line Y)) :
    ∃ F J,Jets Y F J ∧ ∃ m : ℕ,∃ P : I → Fin (m+1) → A p l,
      ∀ᶠ i in u,Left p (readP P i) (raw J i) := by
  obtain ⟨F,m,B,b⟩ := SigmaJets.inverse (SigmaCoarse.closed p l) w
  obtain ⟨J,t⟩ := jets Y F
  choose P h using fun i j => IsLocalRing.residue_surjective (B i j)
  refine ⟨F,J,t,m,P,eventually_all.mpr fun i => eventually_all.mpr fun j => left_at P J i j ?_⟩
  simp only [t.2,h]
  simpa using b (fun k => if k=j then 1 else 0) i

#print axioms left_at
#print axioms left
end
end SigmaPad
