import SigmaCertificatesChart

/-! The residue of every simple root lies on a bounded list determined by the first two residues. -/

namespace SigmaCertificates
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}

def residues (Q : Family 2) (m a q : ℕ) : Finset ℕ :=
  if h : m.Prime then
    let _ : Fact m.Prime := ⟨h⟩
    (residue Q ![(a:ZMod m),(q:ZMod m)]).roots.toFinset.image ZMod.val
  else ∅

lemma cardinal (Q : Family 2) (m a q : ℕ) : (residues Q m a q).card ≤ Q.natDegree := by
  unfold residues
  split
  · rename_i h
    let _ : Fact m.Prime := ⟨h⟩
    exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans natDegree_map_le))
  simp

def Good (Q : Family 2) (m a q x : ℕ) : Prop :=
  value Q ![(a:ℤ),(q:ℤ)] (x:ℤ)=0 ∧
    ¬ m∣ (SigmaLinear.slope Q ![(a:ℤ),(q:ℤ)] (x:ℤ)).natAbs

lemma good_root {Q : Family 2} {a q x : ℕ} (b : m.Prime) (e : Good Q m a q x) :
    x%m∈residues Q m (a%m) (q%m) := by
  let _ : Fact m.Prime := ⟨b⟩
  let v : Fin 2 → ZMod m := ![((a%m:ℕ):ZMod m),((q%m:ℕ):ZMod m)]
  have t : ∀ j,(![(a:ℤ),(q:ℤ)] j:ZMod m)=v j := by
    intro j
    fin_cases j <;> simp [v]
  obtain ⟨n,p⟩ := reduce_pair Q t (show ((x:ℤ):ZMod m)=(x:ZMod m) by simp)
  have g : (residue Q v).derivative.eval (x:ZMod m)≠0 := by
    rw [←p,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun k => e.2 (by simpa using Int.natAbs_dvd_natAbs.mpr k)
  have h : residue Q v≠0 := by
    intro j
    apply g
    simp [j]
  rw [residues,dite_eq_left b]
  refine mem_image.mpr ⟨(x:ZMod m),Multiset.mem_toFinset.mpr ((mem_roots h).mpr ?_),
    ZMod.val_natCast _ _⟩
  rw [IsRoot.def,←n,e.1,Int.cast_zero]

#print axioms cardinal
#print axioms good_root
end
end SigmaCertificates
