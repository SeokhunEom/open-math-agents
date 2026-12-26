import SigmaCliffAll

/-! A broad value algebraic over two coordinates forces breadth of the
coordinate pair. Detect independence with either choice of first coordinate. -/

namespace SigmaInletWide
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open IntermediateField Polynomial
open SigmaTables (constantField constants input Broad)
open SigmaLookup (lookup Small)
open SigmaGenericPair (pair variableAt)
open SigmaDune (base)
variable {u : Ultrafilter ℕ} {M A B V : ℕ → ℕ} {l : Tendsto M u atTop}
variable {X : U u}

lemma decode (h : IsAlgebraic (adjoin (constants l) {N u A,N u B}) X) :
    X∈lookup l (input A B) := by
  let c := input A B
  let C := ((lookup l c).toSubfield).toIntermediateField
    (show ∀ z : constants l,algebraMap (constants l) (U u) z∈(lookup l c).toSubfield from
      fun z => SigmaTables.plain_le l c z.property)
  have b : adjoin (constants l) {N u A,N u B}≤ C := by
    apply adjoin_le_iff.mpr
    rintro _ (rfl|h₀)
    · exact SigmaLookup.on_label l c (fun _ j => (j true:ℚ))
    rw [Set.mem_singleton_iff] at h₀
    rw [h₀]
    exact SigmaLookup.on_label l c (fun _ j => (j false:ℚ))
  obtain ⟨f,n,e⟩ := h
  rw [aeval_def,←eval_map] at e
  exact SigmaTables.read_closed (l:=l) c _ (fun t => b t.2) f n e

lemma readable (v : IsAlgebraic (adjoin (constants l) {N u A,N u B}) (N u V)) :
    Small u M (input A B) V := by
  have w : Small u M (input A B) (fun i => (V i:ℚ)) := SigmaLookup.read_mk.mp (decode v)
  simpa using w.map (fun t => t.num.natAbs)

lemma broad_label {I J : Type} {x : ℕ → I} {a : ℕ → J} (b₀ : Broad u M x) (e : Small u M a x) : Broad u M a := by
  intro k A p
  obtain ⟨B,q₀,m⟩ := e ((k+1)*2)
  let W n := (A n).biUnion (B n)
  have w : ∀ᶠ n in atTop,(W n).card^(k*2+1+1)≤ n^(k*2+1) := by
    filter_upwards [p,q₀] with n d t
    let L := (A n).sup (fun j => (B n j).card)
    have r : L^((k+1)*2)≤ n := by
      rcases (A n).eq_empty_or_nonempty with v|v
      · simp [L,v]
      obtain ⟨j,_,c⟩ := exists_mem_eq_sup _ v (fun j => (B n j).card)
      unfold L
      rw [c]
      exact t j
    have h : (W n).card≤(A n).card*L :=
      card_biUnion_le_card_mul _ _ _ (fun _ j => le_sup (f:=fun s => (B n s).card) j)
    rw [show k*2+1+1=(k+1)*2 by omega,pow_succ n]
    refine (Nat.pow_le_pow_left h _).trans ?_
    rw [mul_pow,pow_mul (A n).card,pow_mul n]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left d _) r
  filter_upwards [b₀ _ W w,m] with i h j using fun v => h (mem_biUnion.mpr ⟨_,v,j⟩)

lemma free (t : N u A∉constants l) (f : variableAt u B∉base l A) :
    AlgebraicIndependent (constants l) (pair u A B) := by
  let z := Sum.elim (fun _ : Unit => variableAt u A) (fun _ : Unit => variableAt u B)
  have i : AlgebraicIndependent (constants l) z := by
    apply ai_sum_iff.mpr
    rw [Set.range_const,algebraicIndependent_unique_type_iff,algebraicIndependent_unique_type_iff]
    exact ⟨fun h => t (SigmaTables.algebraic h),fun h => f (mem_acl.mpr h)⟩
  let e := fun b : Bool => if b then (Sum.inl () : Unit ⊕ Unit) else Sum.inr ()
  have inj : Function.Injective e := by intro b c;cases b <;> cases c <;> simp [e]
  convert! i.comp e inj using 1
  funext j
  cases j <;> rfl

lemma outside (v : IsAlgebraic (adjoin (constants l) {N u A,N u B}) (N u V))
    (n : N u V∉base l A) : N u B∉base l A := by
  intro k
  have b : (constantField l).adjoinSet {N u A,N u B}≤base l A := by
    refine adjoinSet_le_iff.mpr ⟨SigmaQuota.lower _ _,?_⟩
    rintro _ (rfl|h)
    · exact SigmaQuota.enters _ _
    exact (Set.mem_singleton_iff.mp h).symm ▸ k
  have w : N u V∈((constantField l).adjoinSet {N u A,N u B}).acl := mem_acl.mpr v
  exact n ((acl_mono b).trans (acl_acl _).le w)

theorem left (b : Broad u M V)
    (v : IsAlgebraic (adjoin (constants l) {N u A,N u B}) (N u V))
    (t : N u A∉constants l) (n : N u V∉base l A) :
    Broad u M (input A B) ∧ AlgebraicIndependent (constants l) (pair u A B) :=
  ⟨broad_label b (readable v),free t (outside v n)⟩

theorem right (b : Broad u M V)
    (v : IsAlgebraic (adjoin (constants l) {N u A,N u B}) (N u V))
    (t : N u B∉constants l) (n : N u V∉base l B) :
    Broad u M (input A B) ∧ AlgebraicIndependent (constants l) (pair u A B) := by
  refine ⟨broad_label b (readable v),?_⟩
  rw [Set.pair_comm] at v
  have h := free t (outside v n)
  have inj : Function.Injective (fun b : Bool => !b) := by
    intro a c
    cases a <;> cases c <;> simp
  convert! h.comp _ inj using 1
  funext j
  cases j <;> rfl

#print axioms decode
#print axioms readable
#print axioms broad_label
#print axioms free
#print axioms outside
#print axioms left
#print axioms right

end
end SigmaInletWide

