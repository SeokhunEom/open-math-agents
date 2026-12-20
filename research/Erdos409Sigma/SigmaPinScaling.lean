import SigmaPinWalk
import SigmaProbesRestrict

/-! A scalar identity in an independent basis holds on the coefficient rows themselves. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}
open SigmaPackBox (Low Fit width)
open SigmaTri (field)
open SigmaQuint (Window origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next Captures zero)
variable {I : Type} {Z : I → U u}
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}
open SigmaLookup (Small)
open SigmaProbes (sample lift form tables determined)
variable [Fintype I] {o y₁ y₂ : ℕ → I → ℚ} {r : ℕ → ℚ}

lemma scaling (m : LinearIndependent (Tables l) Z)
    (a : Small u N plain y₁) (b : Small u N plain y₂)
    (t : liftQ u r∈Tables l)
    (e : form (lift u y₁) Z=liftQ u r*form (lift u y₂) Z) :
    ∀ᶠ i in u,y₁ i=r i • y₂ i := by
  have g : lift u y₁ = fun j => liftQ u r*lift u y₂ j := by
    apply determined m (tables l a) (fun j => mul_mem t (tables l b j))
    rw [e]
    simp only [form,mul_sum,mul_assoc]
  have h (j : I) := congrFun g j
  simp only [SigmaProbes.lift,←map_mul,mk_eq_mk,Pi.mul_apply] at h
  filter_upwards [eventually_all.mpr h] with i v
  exact funext v

lemma one (h : form (lift u o) Z=1) : ∀ᶠ i in u,form (o i) (sample Z i)=1 := by
  have p : liftQ u (fun i => form (o i) (sample Z i))=1 := by
    rw [←SigmaProbes.form_lift,SigmaProbes.lift_sample]
    exact h
  rw [←map_one (liftQ u)] at p
  exact mk_eq_mk.mp p

#print axioms scaling
#print axioms one
end
end SigmaPin
