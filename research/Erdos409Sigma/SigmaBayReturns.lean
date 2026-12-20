import SigmaBayIndex

/-! Modulo the level, gaps of same-colour starts pack disjointly within each common quotient. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaGaps (lag Later Apart spread intervals shorter occurs)
variable {i : ℕ}

theorem returns (s : Sample u x V H K p) (miss : ∀ j,¬Squarefree (x j))
    (v : Small u V plain c) (t : ∀ᶠ i in u,P i) :
    ∃ h f : ℕ → ℕ,Dash u V h ∧
      ∀ᶠ i in u,0< h i ∧ P (f i) ∧ V (f i)=V i ∧ c (f i)=c i ∧ p (f i)=p i+h i := by
  let w i := (p i/V i,c i)
  let b := lag V p P w
  have q : Apart V w P (fun i => p i%V i) b := by
    intro i j a r l e z
    have y : p i/V i=p j/V j := congrArg Prod.fst e
    have u₀ := Nat.mod_add_div (p i) (V i)
    have u₁ := Nat.mod_add_div (p j) (V j)
    rw [y,l] at u₀
    have y₀ : p i+b i≤ p j ∨ p j+b j≤ p i := intervals s.inject i j a r l e z
    simp only [l]
    omega
  have d : Dash u V b := by
    apply spread (C:=1) s.top s.full (((index s miss).small s.top).pair v) q
    filter_upwards [t,s.top.eventually (eventually_gt_atTop 0)] with i h r
    exact ⟨h,by rw [one_mul];exact Nat.mod_lt _ r⟩
  have g : ∀ᶠ i in u,Later V p P w i (b i) := (shorter s.top d).mono fun _ => occurs
  choose! f a y z r using fun i (t : Later V p P w i (b i)) => t.2
  exact ⟨b,f,d,g.mono fun i e => ⟨e.1,a i e,y i e,congrArg Prod.snd (z i e),r i e⟩⟩

#print axioms returns
end
end SigmaBay
