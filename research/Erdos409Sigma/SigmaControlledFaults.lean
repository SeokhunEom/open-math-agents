import SigmaControlledStable
import SigmaControlledRepeat

/-! A failed height bound produces a new row of the triangular obstruction. -/

namespace SigmaControlled
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : SigmaCorrespondence.Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}
open SigmaCorrespondence (Axes phi flow compare_flow Separates Step generated Compatible implicit_value)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {s s' : L}
variable {P : Route F} {u v p h : ℤ} {W : Submodule F L}

def Clean (P : Route F) (I J : Set L) :=
  ∀ g : L →ₗ[F] L,(∀ x ∈ I,P.Low (g x)) → ∀ x ∈ J,P.Fit (g x)

def Good (P : Route F) (n : ℕ) (t : ℤ) (k : ℕ) :=
  ∃ (u p : ℤ) (m : ℕ), t ≤ u ∧ 2 ≤ p ∧ n ≤ m ∧ u+p+m+1 ≤ t+k ∧
    Clean P (Interval P u m) (Interval P u (p.toNat+m+1)) ∧
    ∃ G : SigmaCorrespondence.Graph L,G.Fixes F ∧ ∀ i : ℕ,i ≤ m → Match G P (u+i) (u+p+i)

def Faults (P : Route F) (n d : ℕ) (t : ℤ) (k : ℕ) :=
  ∃ u : ℤ,t ≤ u ∧ u+n ≤ t+k ∧ ∃ (f : ℕ → L →ₗ[F] L) (v : ℕ → L),
    ∀ j : ℕ,j < d → v j ∈ Interval P t k ∧
      (∀ x ∈ Interval P u n,P.Low (f j x)) ∧
      (∀ i : ℕ,i < j → P.Low (f i (v j))) ∧ ¬ P.Fit (f j (v j))

lemma sub (P : Route F) (a : u ≤ v) (b : v+n ≤ u+m) : Interval P v n ⊆ Interval P u m := by
  rintro x ⟨i,l,r,q⟩
  exact ⟨i,a.trans l,r.trans_le b,q⟩

lemma Good.up (e : Good P n v m) (a : u ≤ v) (b : v+m ≤ u+k) : Good P n u k := by
  obtain ⟨t,p,r,j,l,s,h,z⟩ := e
  exact ⟨t,p,r,a.trans j,l,s,h.trans b,z⟩

lemma Faults.up (e : Faults P n d v m) (a : u ≤ v) (b : v+m ≤ u+k)
    (g : L →ₗ[F] L) (y : L) (c : y ∈ Interval P u k)
    (r : ∀ x ∈ Interval P v m,P.Low (g x)) (s : ¬ P.Fit (g y)) : Faults P n (d+1) u k := by
  obtain ⟨t,j,l,f,z,h⟩ := e
  refine ⟨t,a.trans j,l.trans b,(fun i => Nat.casesOn i g f),(fun i => Nat.casesOn i y z),?_⟩
  rintro (_|i) e
  · exact ⟨c,fun x k => r x (sub P j l k),fun i a => by omega,s⟩
  obtain ⟨i₁,i₂,i₃,i₄⟩ := h i (by omega)
  refine ⟨sub P a b i₁,i₂,?_,i₄⟩
  rintro (_|o) b
  · exact r _ i₁
  exact i₃ o (by omega)

#print axioms sub
#print axioms Good.up
#print axioms Faults.up
end
end SigmaControlled
