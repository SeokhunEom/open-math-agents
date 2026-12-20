import SigmaCoding3Fixed

/-! A finite list of four-variable equations gives finite matching types. -/

namespace SigmaCoding3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaMatch3 (Route Match Types)
open SigmaEncoding (join fixes)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}
variable [Algebra K M] {I : Type} [Fintype I] {J : ℤ → Fin 3 → B}

theorem types (k : F≤K) (w : I → Quad K)
    (a : ∀ i,AlgebraicIndependent K (axis P i))
    (h : ∀ i,∃ j,w j≠0 ∧ MvPolynomial.aeval ![P.A i,P.Q i,P.Q (i+1),P.Q (i+1+1)] (w j)=0)
    (b : ∀ i,B=(adjoin K (Set.range (axis P i))).acl) :
    Types P := by
  have d (i : ℤ) (j : Fin 3) : axis P i j ∈ B := by
    rw [b i]
    exact le_acl _ (subset_adjoin K _ ⟨j,rfl⟩)
  let V (i : ℤ) (j : Fin 3) : B := ⟨_,d i j⟩
  have c : ∀ i j,(V i j : L)=axis P i j := fun _ _ => rfl
  choose f e using fun i => embed (axis P i) (a i) (b i)
  have g (i : ℤ) := fixed w a h c (f i) i (fun j => e i j _ rfl)
  intro m
  let T := (j : Fin m) → ↥(levels (symbol K) w j.val)
  let tag (i : ℤ) : T := fun j => ⟨_,g i j.val⟩
  refine ⟨T,inferInstanceAs (Finite T),tag,?_⟩
  intro u v q
  refine ⟨join (f u) (f v),fun _ h => fixes _ _ _ (k h),?_⟩
  intro n m₀
  have t : view V (f u) u n=view V (f v) v n :=
    congrArg Subtype.val (congrFun q ⟨n,m₀⟩)
  have r (j : Fin 3) : join (f u) (f v) (axis P (u+n) j) (axis P (v+n) j) :=
    ⟨V (u+n) j,V (v+n) j,rfl,rfl,congrFun t j⟩
  exact ⟨r 0,r 1⟩

#print axioms types
end
end SigmaCoding3
