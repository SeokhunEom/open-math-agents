import SigmaCorrespondenceEvaluation

/-! Transfer the derivative of an algebraic coordinate through any matching of its two inputs. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}

lemma implicit_value [CharZero L] (a : Compatible G D E (B : Set L)) (r : G x y)
    (h : IsAlgebraic B x) : G (D x) (E y) := by
  let p := minpoly B x
  have e : aeval x p=0 := minpoly.aeval B x
  obtain ⟨v,w,t,b,c,f,g⟩ := evaluate a r p
  have z := (G.same b).mp e
  have n : aeval x (derivative p) ≠ 0 :=
    (minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero e
  have m : w ≠ 0 := mt (G.same c).mpr n
  rw [z,map_zero,zero_sub] at g
  rw [e,map_zero,zero_sub,←g] at f
  have y := G.div (G.neg f) c
  rwa [neg_neg,neg_neg,mul_div_cancel_left₀ _ n,mul_div_cancel_left₀ _ m] at y

lemma axes [CharZero L] (a : G.Fixes F) (s : G x x') (t : G y y') (r : G z z')
    (h : IsAlgebraic (adjoin F ({x,y} : Set L)) z)
    (p : G (D x) (E x')) (q : G (D y) (E y')) :
    G (D z) (E z') := by
  refine implicit_value (generated a ?_) r h
  intro z k
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k
  rcases k with rfl|rfl
  · exact ⟨_,s,p⟩
  exact ⟨_,t,q⟩

#print axioms implicit_value
#print axioms axes
end
end SigmaCorrespondence
