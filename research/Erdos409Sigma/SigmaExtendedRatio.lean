import SigmaExtendedReady

/-! The second unknown base has image divisible by its target base. -/

namespace SigmaExtended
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

lemma regular_ratio (P : Route F) (b : Alternative F P.A P.Q P.T) {i j : ℤ}
    (g : (x⁻¹*P.S i)⁻¹∈P.R j) : x∈P.R j := by
  rw [mul_inv,inv_inv] at g
  simpa only [mul_assoc,inv_mul_cancel₀ (P.scale i),mul_one] using mul_mem g (P.scale_mem b i j)

lemma image_ratio [CharZero L] (f : G.Fixes F)
    (c₀ : Alternative F P.A P.Q P.T) (b : Match G P (u+1) (v+1)) (g : G (P.Q (u+2)) (t*P.Q (v+2)))
    (e : G (P.Q (u+3)) y) (h : t∈F) (n : t≠0)
    (k : ∀ j w,G (P.S (u+1)) w → w⁻¹∈P.R j) :
    ∃ w∈P.R (v+2),G (P.Q (u+3)) (w*P.Q (v+3)) := by
  let z := y/P.Q (v+3)
  have a : G (P.Q (u+3)) (z*P.Q (v+3)) := by
    unfold z
    rwa [div_mul_cancel₀ _ (P.nz _)]
  have p : z≠0 := div_ne_zero (mt (G.same e).mpr (P.nz _)) (P.nz _)
  have m := P.motion (u+1)
  have l := P.motion (v+1)
  simp only [show u+1+1=u+2 by omega,show v+1+1=v+2 by omega,
    show u+1+2=u+3 by omega,show v+1+2=v+3 by omega] at m l
  have c := m.compare f l b.1 b.2 g h n (P.nz _) (P.nz _) a (P.nz _) (P.nz _) p
  exact ⟨z,regular_ratio P c₀ (k _ _ c),a⟩

#print axioms regular_ratio
#print axioms image_ratio
end
end SigmaExtended
