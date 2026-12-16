import SigmaMenusEscape

/-! Choose a worst parameter at each level for the largest failing exponent. -/

namespace SigmaMenus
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
variable {I J K H : Type} {V W : ℕ → Finset J}
variable {X : ℕ → I → Prop} {Y : I → K} {P : ℕ → I → J → Prop} {g : ℕ → I}

lemma monotone {d m n : ℕ} (p : 0<n) (t : d ≤ m) {S : I → Prop}
    (h : coversAt d n S Y P) : coversAt m n S Y P := by
  obtain ⟨E,V,s,b,a⟩ := h
  refine ⟨E,V,SigmaPrefixList.relax (m:=d+1) (k:=m+1) p (by omega) s (by omega),
    b.trans t,?_⟩
  intro i e
  rcases a i e with v|⟨y,r,k,w,j⟩
  · exact .inl v
  exact .inr ⟨y,r,k,w.trans t,j⟩

lemma uniform [Nonempty H] (S : ℕ → H → I → Prop)
    (h : ∀ B : ℕ → H,Covers (fun n => S n (B n)) Y P) :
    ∃ d : ℕ,0<d ∧ ∀ᶠ n : ℕ in atTop,∀ p,coversAt d n (S n p) Y P := by
  let bad := fun n k => ∃ p,¬coversAt k n (S n p) Y P
  let top := fun n => Nat.findGreatest (bad n) n
  let B := fun n => if e : bad n (top n) then e.choose else Classical.arbitrary H
  obtain ⟨d,v,z⟩ := h B
  refine ⟨d,v,?_⟩
  filter_upwards [z,eventually_ge_atTop d] with n a m
  intro p
  by_contra f
  have b : bad n d := ⟨p,f⟩
  have t : bad n (top n) := Nat.findGreatest_spec m b
  have q := monotone (v.trans_le m) (Nat.le_findGreatest m b) a
  dsimp only [B] at q
  rw [dite_eq_left t] at q
  exact t.choose_spec q

#print axioms monotone
#print axioms uniform
end
end SigmaMenus
