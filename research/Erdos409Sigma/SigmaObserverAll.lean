import SigmaTwoDirectionsAll

/-! Transfer a loss of algebraic rank in a generating tuple to an arbitrary tuple of the same length. -/

namespace SigmaObserver
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaTwoDirections
open SigmaFork (Packet Equation substitute pull_back)

variable {I K : Type} [Field K] [CharZero K] [Fintype I] [LinearOrder I]
variable {f : I → Bool} {prev : I → I} {dir : Bool} {shift : I → Option I}
variable {u : Ultrafilter ℕ} {m : ℕ → ℕ} {v : ℕ → Packet I}

omit [LinearOrder I] in
lemma transfer [Algebra.EssFiniteType ℚ K] (a b : I → K)
    (gen : IntermediateField.adjoin ℚ (Set.range a)=⊤)
    (dep : ¬AlgebraicIndependent ℚ a) : ¬AlgebraicIndependent ℚ b := by
  intro ind
  have full : ⊤≤ Submodule.span K (Set.range (dlog ℚ ∘ a)) := by
    rw [Set.range_comp,span_dlog_eq]
    exact (dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))).ge
  apply dep
  apply li_dlog_iff.mp
  exact linearIndependent_of_top_le_span_of_card_le_finrank full
    (li_dlog_iff.mpr ind).fintype_card_le_finrank

#print axioms transfer
end
end SigmaObserver

/-! Choose observations from any inputs or cofactors while keeping the initial parameter. -/

namespace SigmaObserver
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaTwoDirections
open SigmaFork (Packet Equation substitute pull_back)

variable {I K : Type} [Field K] [CharZero K] [Fintype I] [LinearOrder I]
variable {f : I → Bool} {prev : I → I} {dir : Bool} {shift : I → Option I}
variable {u : Ultrafilter ℕ} {m : ℕ → ℕ} {v : ℕ → Packet I}

def view (sel : I → I ⊕ I) (v : Packet I) (j : Option I) :=
  j.elim v.root (fun i => Sum.elim v.x v.a (sel i))

theorem limit (sel : I → I ⊕ I) (tm : Tendsto m u atTop) (g : ∀ i, Valid dir f prev shift (m i) (v i)) :
    ∃ P : Equation I, P≠0 ∧ ∀ᶠ i in u, substitute P (view sel (v i))=0 := by
  let H := fun i => log ((m i^5:ℕ):ℝ)
  have tp : Tendsto (fun i => m i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (m i)) tm
  have hl : Tendsto H u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tp)
  have hv (i) : H i≤ 5*log (m i:ℝ) := by
    unfold H
    rw [Nat.cast_pow,Real.log_pow]
    norm_num

  let q := fun i => Sum.elim (v i).x (v i).a
  obtain ⟨K,r,cz,fg,φ,z,w,ez,ew,model,gen⟩ := makeModel hl (N u (fun i => (v i).root)) (Z u q)
    (bounded_input hl (fun i => (g i).pos)
      (fun i => log_le_nat (g i).pos (g i).cap))
    (fun j => bounded_input hl (X:=fun i => q i j) (fun i => ((g i).pos_cap j).1)
      (fun i => log_le_nat ((g i).pos_cap j).1 ((g i).pos_cap j).2))
  let x := fun j => w (Sum.inl j)
  let a := fun j => w (Sum.inr j)
  have eq : Sum.elim x a=w := by funext j;cases j <;> rfl
  have dep := dependent (x:=x) (a:=a) g ez (fun j => ew (Sum.inl j))
    (fun j => ew (Sum.inr j)) model hv (by rw [eq];exact gen)
  have t := lift_tree (x:=x) (a:=a) g ez (fun j => ew (Sum.inl j)) (fun j => ew (Sum.inr j))
  have ok := lift_ok (x:=x) (a:=a) g (φ:=φ) (fun j => ew (Sum.inl j)) (fun j => ew (Sum.inr j))
  have gen' := generate t (fun i => ok i .base) (by rw [eq];exact gen)
  let b (j : Option I) := j.elim z (fun i => w (sel i))
  apply pull_back (φ:=φ) (transfer _ b gen' dep)
  intro j
  cases j with
  | none => exact ez
  | some j => exact ew (sel j)

#print axioms limit
end
end SigmaObserver

/-! Uniformize over large scales, then specialize the common parameter outside a finite set. -/

namespace SigmaObserver
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaTwoDirections
open SigmaFork (Packet Equation substitute pull_back)

variable {I : Type} [Fintype I] [LinearOrder I]

theorem uniform (sel : I → I ⊕ I) (dir : Bool) (f : I → Bool) (prev : I → I) (shift : I → Option I) :
    ∃ P : Equation I, P≠0 ∧ ∃ L : ℕ, ∀ m> L, ∀ v, Valid dir f prev shift m v →
      substitute P (view sel v)=0 := by
  obtain ⟨r,hr⟩ := exists_surjective_nat (Equation I)
  let good (i : ℕ) := (Finset.range (i+1)).filter (fun j => r j≠0)
  let p (i : ℕ) := ∏ j ∈ good i, r j
  have np (i : ℕ) : p i≠0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hj => (Finset.mem_filter.mp hj).2
  by_contra! fail
  choose m big v g missed using fun i : ℕ => fail (p i) (np i) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto m u atTop := tendsto_atTop_mono (fun i => (big i).le) tl
  obtain ⟨P,nP,eq⟩ := limit sel tm g
  obtain ⟨j,rfl⟩ := hr P
  obtain ⟨i,w,l⟩ := (eq.and (tl.eventually (eventually_ge_atTop j))).exists
  have goodj : j∈good i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),nP⟩
  apply missed i
  unfold substitute p
  rw [map_prod]
  exact Finset.prod_eq_zero goodj w


omit [Fintype I] [LinearOrder I] in
lemma fibre (P : Equation I) (np : P≠0) :
    ∃ M : ℕ, ∀ x> M, ∃ a : I → ℕ, substitute P (fun j => j.elim x a)≠0 := by
  let E := {x : ℕ | ∀ a : I → ℕ, substitute P (fun j => j.elim x a)=0}
  suffices E.Finite by
    obtain ⟨M,h⟩ := this.bddAbove
    refine ⟨M,fun x l => ?_⟩
    by_contra! bad
    exact (not_le_of_gt l) (h (show x∈E from bad))
  by_contra hi
  have inf : E.Infinite := hi
  let S (j : Option I) : Set ℚ :=
    j.elim (Nat.cast '' E) (fun _ => Set.range Nat.cast)
  have hs (j) : (S j).Infinite := by
    cases j with
    | none => exact inf.image Nat.cast_injective.injOn
    | some i => exact Set.infinite_range_of_injective Nat.cast_injective
  apply np
  apply MvPolynomial.funext_set S hs
  intro w hw
  obtain ⟨x,hx,h0⟩ := (show w none∈(Nat.cast '' E : Set ℚ) from hw none trivial)
  have every (j : I) : ∃ a : ℕ, (a:ℚ)=w (some j) := hw (some j) trivial
  choose t ht using every
  have eq : (fun j : Option I => ((j.elim x t:ℕ):ℚ))=w := by
    funext j
    cases j with
    | none => exact h0
    | some j => exact ht j
  rw [map_zero,←eq]
  exact hx t

#print axioms uniform
#print axioms fibre
end
end SigmaObserver
