import SigmaCorrespondenceGenerated

/-! Compare a polynomial, its formal derivative and the contribution from varying its coefficients at matched arguments. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}

lemma evaluate (a : Compatible G D E (B : Set L)) (r : G x y) (p : B[X]) :
    ∃ v w t,G (aeval x p) v ∧ G (aeval x (derivative p)) w ∧
      G (D (aeval x p)-aeval x (derivative p)*D x) t ∧ E v-w*E y=t := by
  induction p using Polynomial.induction_on' with
  | add p q f g =>
    obtain ⟨b,c,d,h,i,j,k⟩ := f
    obtain ⟨u,v,w,m,n,s,t⟩ := g
    rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact ⟨_,_,_,G.add h m,G.add i n,G.add j s,by
      rw [map_add,add_mul,add_sub_add_comm,k,t]⟩
  | monomial n c =>
    obtain ⟨v,h,g⟩ := a _ c.property
    simp only [aeval_monomial,derivative_monomial,Derivation.leibniz,
      Derivation.leibniz_pow,smul_eq_mul,map_mul,map_natCast]
    refine ⟨_,_,y^n*E v,G.mul h (G.pow r n),G.mul (G.mul h (G.nat n)) (G.pow r (n-1)),?_,?_⟩
    · convert! G.mul (G.pow r n) g using 1
      change _ = x^n*D (algebraMap B L c)
      ring
    simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul]
    ring

#print axioms evaluate
end
end SigmaCorrespondence
