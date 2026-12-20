import SigmaMatch3Transport

/-! The factorization test restricts the next base once a pair matches. -/

namespace SigmaMatch3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaCorrespondence
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w a' q' r' b' c' t' w' : L}

structure Route (F : Subfield L) where
  A : ℤ → L
  Q : ℤ → L
  T : Subring L
  R : ℤ → Subring L
  nz : ∀ i,Q i ≠ 0
  nonconstant : ∀ i,Q i ∉ F
  step : ∀ i,Step (A i) (Q i) (A (i+1)) (Q (i+1))
  motion : ∀ i,Motion3 F (Q i) (A (i+1)) (Q (i+1)) (Q (i+2)) (Q (i+3))
  base : ∀ x∈F,x∈T
  coords : ∀ i,A i∈T ∧ Q i∈T
  rigid : ∀ i x y,x∈T → y∈T → y∉F → x*y^2=A i*Q i^2 → ∃ t∈F,t≠0 ∧ y=t*Q i
  regular : ∀ i,T ≤ R i
  separate : ∀ i,Separates F (R i) (Q i) (Q (i+1))

variable {P : Route F} {u v p h : ℤ} {W : Submodule F L}

def Match (G : SigmaCorrespondence.Graph L) (P : Route F) (u v : ℤ) :=
  G (P.A u) (P.A v) ∧ G (P.Q u) (P.Q v)

lemma Match.identify (f : G.Fixes F) (b : Match G P u v)
    (m : G (P.A (u+1)) x) (j : G (P.Q (u+1)) y)
    (c : x∈P.T) (d : y∈P.T) :
    ∃ t∈F,t≠0 ∧ G (P.Q (u+1)) (t*P.Q (v+1)) := by
  have e := (P.step u).transfer b.1 b.2 j m
  have k : x*y^2=P.A (v+1)*P.Q (v+1)^2 :=
    add_right_cancel (e.trans (Eq.symm (P.step v)))
  obtain ⟨t,h,n,rfl⟩ := P.rigid (v+1) _ _ c d (SigmaExtended.outside f j (P.nonconstant _)) k
  exact ⟨t,h,n,j⟩

#print axioms Match.identify
end
end SigmaMatch3
