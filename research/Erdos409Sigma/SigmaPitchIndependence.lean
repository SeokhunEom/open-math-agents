import SigmaPitchSampling

/-! Broadness is incompatible with gaining more than the initial height exponent. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset
open SigmaTall (Step Slot Rows items array start independent reindex history
  Sample Samples Choice Accounts index exists_rows)
variable {width w : ℕ}
open SigmaTri (cl prior shared)
open SigmaCargo (earlier move)

open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a d y b : ℕ → (Step width) → ℕ}
variable {modes : Step width → Option ℚ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}

theorem limit_independence (l : Tendsto V u atTop) (h : Pattern w u V L r x a d y b modes)
    (many : Broad u V r)
    (tr : ∀ i,IsAlgebraic (adjoin (constants l) (insert (SigmaUltralog.N u r)
      ((Z u x) '' Set.Iio i))) (facts (u:=u) state modes x a d i))
    (dr : ∀ i,IsAlgebraic (adjoin (constants l) (insert (SigmaUltralog.N u r)
      ((Z u x) '' Set.Iio i))) (facts (u:=u) extra modes x a d i))
    (ai : AlgebraicIndependent (constants l) (Z u (items r x))) : False := by
  obtain ⟨A₀,fa,sa,ta⟩ := SigmaCargo.finite_base l tr
  obtain ⟨D₀,fd,sd,td⟩ := SigmaCargo.finite_base l dr
  let T := A₀ ∪ D₀
  have fin : T.Finite := fa.union fd
  have sub : T ⊆ constants l := Set.union_subset sa sd
  have tri : earlier T (SigmaUltralog.N u r) (Z u x) (facts (u:=u) state modes x a d) := by
    intro i
    refine acl_mono (adjoin.mono ℚ _ _ ?_) (ta i)
    exact Set.union_subset_union Set.subset_union_left (Set.Subset.refl _)
  have mult : SigmaCargo.earlier T (SigmaUltralog.N u r) (Z u x) (facts (u:=u) extra modes x a d) := by
    intro i
    refine acl_mono (adjoin.mono ℚ _ _ ?_) (td i)
    exact Set.union_subset_union Set.subset_union_right (Set.Subset.refl _)
  have gen : AlgebraicIndependent (lookup l plain) (coords u (items r x)) :=
    SigmaTables.arbitrary ai fun j =>
      SigmaDouble.nat_small (k:=width) l (h.bound.mono fun _ e => e j)
  have broad : Broad u V (items r x) := many.map (fun z => z none) (.of_forall fun _ => rfl)
  obtain ⟨v,t,e⟩ := exists_rows (T:=T) gen broad (SigmaDouble.small_labels l fin sub) (h.strict l)
  obtain ⟨A,g,s,z⟩ := e.accounting l fin sub
  obtain ⟨m,C,p,big,sm,k⟩ := z.many
  exact h.prohibit (e.top l) big (e.head.eventually h.low) z.pos sm (bounded_items z h p)
    (fun i => e.projects (p i)) (fun i => e.scale (p i)) (fun i => z.named (p i)) tri mult k

#print axioms limit_independence
end
end SigmaPitch
