import SigmaCorrespondenceMotion

/-! The next cofactor is determined by the source and the next prime. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}

def Step (a q b r : L) := b*r^2+1=(a+1)*phi q

lemma Step.transfer (s : Step a q b r) (i : G a a') (j : G q q') (k : G r r')
    (l : G b b') : Step a' q' b' r' :=
  (G.eq (G.add (G.mul l (G.pow k 2)) G.one) (G.mul (G.add i G.one) (G.phi j))).mp s

lemma Step.form (s : Step a q b r) (m : r≠0) :
    b=((a+1)*phi q-1)/r^2 := by
  rw [←show b*r^2+1=(a+1)*phi q from s,add_sub_cancel_right,mul_div_cancel_right₀ _ (pow_ne_zero _ m)]

lemma Step.next (s : Step a q b r) (s' : Step a' q' b' r') (i : G a a') (j : G q q')
    (k : G r (t*r')) (m : r≠0) (n : r'≠0) : G b (b'/t^2) := by
  rw [s.form m,s'.form n,div_div, mul_comm (r'^2) (t^2), ←mul_pow]
  exact G.div (G.sub (G.mul (G.add i G.one) (G.phi j)) G.one) (G.pow k 2)

#print axioms Step.transfer
#print axioms Step.form
#print axioms Step.next
end
end SigmaCorrespondence
