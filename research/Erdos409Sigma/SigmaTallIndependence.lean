import SigmaTallIndependent
import SigmaTablesDisjoint

/-! At most the chosen power exponent many successive fresh prime choices are possible. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
open Finset
variable {width : ℕ}
open SigmaTri (cl prior contained zero shared)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}

theorem limit_independence (l : Tendsto V u atTop) (h : Pattern u V L r x a y b)
    (many : Broad u V r)
    (tr : ∀ i,IsAlgebraic (adjoin (constants l) (insert (SigmaUltralog.N u r)
      ((Z u x) '' Set.Iio i))) (Z u a i*Z u x i^2))
    (ai : AlgebraicIndependent (constants l) (Z u (items r x))) : False := by
  obtain ⟨T,fin,sub,tri⟩ := finite_base l tr
  have gen : AlgebraicIndependent (lookup l plain) (coords u (items r x)) :=
    SigmaTables.arbitrary ai fun j =>
      SigmaDouble.nat_small (k:=width) l (h.bound.mono fun _ e => e j)
  have broad : Broad u V (items r x) := many.map (fun z => z none) (.of_forall fun _ => rfl)
  obtain ⟨v,t,e⟩ := exists_rows (T:=T) gen broad (SigmaDouble.small_labels l fin sub) (h.strict l)
  obtain ⟨A,g,s,z⟩ := e.accounting l fin sub
  obtain ⟨m,C,p,big,sm,k⟩ := z.many
  exact h.prohibit (e.top l) big (e.head.eventually h.low) z.pos sm (bounded_items z h p)
    (fun i => e.projects (p i)) (fun i => e.scale (p i)) (fun i => z.named (p i)) tri k
end

#print axioms limit_independence
end
end SigmaTall
