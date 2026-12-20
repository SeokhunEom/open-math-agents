import SigmaContactSource

/-! A bounded relation forces a short integral combination of the two rates to be a logarithmic derivative. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

def Resonance (D : K →+ K) (s : F) (N : ℕ) :=
  ∃ m n : ℤ, m.natAbs≤ N ∧ n.natAbs≤ N ∧ (m≠0 ∨ n≠0) ∧ Ratio D ((m:F)+(n:F)*s)

lemma aligned (h : ¬Resonance D s (3*d)) (p : Ratio D (rate s b-rate s c)) :
    left b=left c ∧ right b=right c := by
  by_contra t
  apply h
  refine ⟨left b-left c,right b-right c,?_,?_,?_,?_⟩
  · unfold left
    omega
  · unfold right
    omega
  · omega
  convert! p using 1
  unfold rate
  push_cast
  ring

theorem resonance [IsDomain K] (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (m : q≠0) (n : r≠0) (bad : ¬LinearIndependent F (powers a q r d)) :
    Resonance D s (3*d) := by
  by_contra z
  apply bad
  apply linearIndependent_iff_notMem_span.mpr
  intro b w
  apply deny l m n b
  refine project_set (B:=slab F a q r b) (β:=rate s) (g:=LinearMap.id (R:=F) (M:=K)) (S:=Set.univ \ {b}) (u:=powers a q r d)
    f ?_ (measured f e p h b) (measured f e p h) w ?_
  · exact fun x u => by change x=0 at u;change D x=0;rw [u,map_zero]
  intro c hc k
  obtain ⟨u,v⟩ := aligned z k
  exact allow u v (Ne.symm hc.2)

#print axioms aligned
#print axioms resonance
end
end SigmaContact
