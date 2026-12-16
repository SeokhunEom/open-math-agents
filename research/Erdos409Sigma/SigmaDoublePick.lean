import SigmaDoubleSelect

/-! Choose independent rows for any degree bound tending to infinity along the refinement. -/

namespace SigmaDouble
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open MvPolynomial SigmaPick
open SigmaPaint (Sparse point)
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type} {bound : ℕ → ℕ}

lemma diagonalAt [Countable H] [∀ n,Nonempty (T n)] (l : Tendsto bound u atTop)
    (P : ∀ n, T n → H → Prop)
    (h : ∀ s : Finset H, ∀ᶠ n in u, ∃ x : T n,∀ i ∈ s, P n x i) :
    ∃ f : ∀ n,T n,∀ i,∀ᶠ n in u,P n (f n) i := by
  let := Encodable.ofCountable H
  let W (k : ℕ) := (range k).preimage (@Encodable.encode H _) Encodable.encode_injective.injOn
  let R (n k : ℕ) := ∃ x : T n, ∀ i ∈ W k,P n x i
  let d (n : ℕ) := Nat.findGreatest (R n) (bound n)
  have e (n) : R n (d n) := by
    apply Nat.findGreatest_spec (Nat.zero_le (bound n))
    exact ⟨Classical.arbitrary _,by simp [W]⟩
  choose f hf using e
  refine ⟨f,fun i => ?_⟩
  let k := Encodable.encode i + 1
  filter_upwards [h (W k),l.eventually (eventually_ge_atTop k)] with n b t
  have g : k ≤ d n := Nat.le_findGreatest (show k ≤ bound n from t) (show R n k from b)
  exact hf n i (mem_preimage.mpr (mem_range.mpr g))

lemma avoidAt [∀ n,Fintype (T n)] [∀ n,Nonempty (T n)]
    (l : Tendsto bound u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Sparse (y n) (bound n) 2)
    (p : MvPolynomial (H ⊕ A) ℚ) (e : p ≠ 0) :
    ∀ᶠ n in u,∃ i : T n, aeval (Sum.elim (point (y n i)) (point (x n))) p ≠ 0 := by
  filter_upwards [survives x v p e,l.eventually
    (eventually_ge_atTop (sumAlgEquiv ℚ H A p).totalDegree)] with n b a
  have w := h n _ (specialize_box (point (x n)) p a) b
  by_contra! g
  have z : (univ.filter fun i => aeval (point (y n i)) (specialize (point (x n)) p) = 0) =
      (univ : Finset (T n)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,iff_true]
    rw [←specialize_eval,g]
  rw [z,card_univ] at w
  have t : 0 < Fintype.card (T n) := Fintype.card_pos
  omega

variable [Finite H] [Finite A] [∀ n,Fintype (T n)] [∀ n,Nonempty (T n)]

lemma augmentAt (l : Tendsto bound u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Sparse (y n) (bound n) 2) :
    ∃ f : ∀ n,T n,AlgebraicIndependent ℚ (Z u (fun n => Sum.elim (y n (f n)) (x n))) := by
  let P := {p : MvPolynomial (H ⊕ A) ℚ // p ≠ 0}
  let W (n : ℕ) (i : T n) (p : P) :=
    aeval (point (Sum.elim (y n i) (x n))) p.val ≠ 0
  have a (s : Finset P) : ∀ᶠ n in u,∃ i,∀ p ∈ s,W n i p := by
    have g : (∏ p ∈ s,p.val) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
    filter_upwards [avoidAt l x y v h _ g] with n m
    obtain ⟨i,t⟩ := m
    have e : Sum.elim (point (y n i)) (point (x n)) =
        point (Sum.elim (y n i) (x n)) := by
      funext j
      cases j <;> rfl
    rw [e,map_prod] at t
    exact ⟨i,prod_ne_zero_iff.mp t⟩
  obtain ⟨f,b⟩ := diagonalAt l W a
  refine ⟨f,algebraicIndependent_iff.mpr fun p t => ?_⟩
  by_contra r
  rw [lift_eval] at t
  exact (mk_ne_zero.mpr (b ⟨p,r⟩)) t

theorem copiesAt (l : Tendsto bound u atTop)
    (x : ℕ → A → ℕ) (y : ∀ n,T n → H → ℕ)
    (v : AlgebraicIndependent ℚ (Z u x)) (h : ∀ n,Sparse (y n) (bound n) 2) (k : ℕ) :
    ∃ f : Fin k → ∀ n,T n,AlgebraicIndependent ℚ
      (Z u (fun n => Sum.elim (fun p : Fin k × H => y n (f p.1 n) p.2) (x n))) := by
  induction k with
  | zero =>
    let g : (Fin 0 × H) ⊕ A → A := Sum.elim (fun i => Fin.elim0 i.1) id
    have t : Function.Injective g := by
      rintro (⟨i,j⟩|i) (⟨k,l⟩|k) w
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · exact Fin.elim0 k
      exact congrArg Sum.inr (show i=k from w)
    refine ⟨Fin.elim0,?_⟩
    convert! v.comp g t using 1
    funext z
    rcases z with ⟨i,_⟩|i
    · exact Fin.elim0 i
    rfl
  | succ k ih =>
    obtain ⟨f,b⟩ := ih
    obtain ⟨g,w⟩ := augmentAt l _ y b h
    refine ⟨Fin.cons g f,?_⟩
    convert! w.comp (split k) (split_injective k) using 1
    funext z
    rcases z with ⟨i,j⟩|i
    · cases i using Fin.cases <;> rfl
    rfl

#print axioms diagonalAt
#print axioms avoidAt
#print axioms augmentAt
#print axioms copiesAt
end
end SigmaDouble
