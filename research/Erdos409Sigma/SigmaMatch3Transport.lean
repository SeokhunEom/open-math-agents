import SigmaTripleStepFresh

/-! Implicit differentiation in three coordinates transports the fourth base up to scale. -/

namespace SigmaMatch3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaCorrespondence
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w a' q' r' b' c' t' w' : L}

def Motion3 (F : Subfield L) (q b r z w : L) :=
  IsAlgebraic (adjoin F ({b,q,r} : Set L)) z ∧
    ∃ (P : Derivation F L L) (s : L),P b=0 ∧ P r=0 ∧ P q=1 ∧ s ∈ F ∧ s≠0 ∧
      phi q*P z=s*z*w

lemma Motion3.scale [CharZero L] (f : G.Fixes F)
    (s : Motion3 F q b r z w) (s' : Motion3 F q' b' r' z' w')
    (i : G b b') (j : G q q') (u : G r r') (k : G z (t*z'))
    (g : t ∈ F) (p : t≠0) (m : z≠0) (n : z'≠0) :
    ∃ y ∈ F,y≠0 ∧ G w (y*w') := by
  obtain ⟨h,P,v,pb,pr,pq,c,d,e⟩ := s
  obtain ⟨_,Q,v',qb,qr,qq,c',d',e'⟩ := s'
  have co : Compatible G P Q {b,q,r} := by
    intro x h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨_,i,by rw [pb,qb];exact G.zero⟩
    · exact ⟨_,j,by rw [pq,qq];exact G.one⟩
    exact ⟨_,u,by rw [pr,qr];exact G.zero⟩
  have l := G.mul (G.phi j) (implicit_value (generated f co) k h)
  have dt : Q t=0 := Q.map_algebraMap (⟨t,g⟩ : F)
  have el : phi q'*Q (t*z') = t*(phi q'*Q z') := by
    rw [Q.leibniz,dt,smul_eq_mul,smul_eq_mul]
    ring
  rw [e,el,e'] at l
  refine ⟨v'/v,F.div_mem c' c,div_ne_zero d' d,?_⟩
  convert! G.div l (G.mul (f _ c) k) using 1 <;> field_simp

#print axioms Motion3.scale
end
end SigmaMatch3
