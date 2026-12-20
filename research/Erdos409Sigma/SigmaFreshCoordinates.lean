import SigmaFreshLog

/-! Use the canonical prime pair throughout a block whose total gain is small. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

abbrev left (x : ℕ → ℕ) (b j : ℕ) := (factors (x (b+j))).1
abbrev right (x : ℕ → ℕ) (b j : ℕ) := (factors (x (b+j))).2

def Holds (n L : ℕ) (x : ℕ → ℕ) (b : ℕ) :=
  SigmaSieve.Chain n L (left x b) (right x b) ∧
    ∀ j≤L,x (b+j)=left x b j*right x b j^2

lemma realize {x : ℕ → ℕ} {b L : ℕ} (s : Chain x) (ns : ∀ j,¬Squarefree (x j))
    (p : 3≤n) (g : x (b+(L+2))≤n^5) (e : n*(x (b+(L+2))-x b)<x b) :
    Holds n L x b := by
  obtain ⟨a,q,h,f,r⟩ := SigmaSupercubic.short_chain (L:=L) (b:=b)
    p s.inc s.gt s.edge s.allowed ns g e
  have y (i) (t : i≤L) : factors (x (b+i))=(a i,q i) :=
    recover ⟨(h i t).1,(h i t).2.1,(h i t).2.2.2.1,(h i t).2.2.2.2.1,r i t⟩
  refine ⟨⟨fun i t => ?_,fun i t => ?_⟩,fun i t => ?_⟩
  · unfold left right
    rw [y i t]
    exact h i t
  · unfold left right
    rw [y _ t,y _ t.le]
    exact f i t
  unfold left right
  rw [y _ t]
  exact r i t

#print axioms realize
end
end SigmaFresh
