import SigmaTallPackets
import SigmaTallAccounts
import SigmaTallPattern
import SigmaDoubleLabels

/-! A common parameter set independent of the number of samples. -/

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

theorem exists_rows (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (a : Broad u V f) (s : Small u V plain (tags T)) (b : ∀ᶠ i in u,∀ j,f i j< V i^(width+1)) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample),Samples u v V f T t := by
  obtain ⟨v,t,h,k,j⟩ := selectRows (packets g a s b)
  exact ⟨v,t,h,k,j⟩
end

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

lemma Samples.accounting (e : Samples u v V f T t) (l : Tendsto V u atTop)
    (fin : T.Finite) (i : T ⊆ constants l) :
    ∃ (A : Type) (_ : Fintype A) (s : ℕ → A → ℕ),Accounts e l s := by
  have sm : ∀ c∈pull e.head '' T,c∈small (rate_top (e.top l)) := by
    rintro _ ⟨c,hc,rfl⟩
    exact SigmaDouble.along_map (l:=l) e.head (SigmaTables.mem_constants.mp (i hc)).1
  obtain ⟨A,f,s,w,p,r,q⟩ := SigmaDouble.parameters (l:=e.top l) (fin.image _) sm
  refine ⟨A,f,s,w,p,r,?_⟩
  intro j c hc
  rw [e.same j hc]
  exact q _ ⟨c,hc,rfl⟩
end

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

lemma bounded_items {e : Samples u v V (items r x) T t} (z : Accounts e l s)
    (h : Pattern u V L r x a y b) (g : Fin m → Choice t) :
    ∀ j,Sum.elim (Z v (start (fun i => index t (g i)) s r))
      (Z v (array (fun i => index t (g i)) x)) j∈small (rate_top (e.top l)) := by
  have k (i : Fin m) (j : (Slot width)) :
      SigmaUltralog.N v (fun n => items r x (index t (g i) n) j)∈small (rate_top (e.top l)) := by
    apply SigmaDouble.nat_small (k:=width) (e.top l)
    filter_upwards [(e.projects (g i)).eventually h.bound] with n hn
    rw [←e.scale (g i)]
    exact hn j
  rintro ((j|i)|w)
  · exact z.bounded j
  · exact k i none
  exact k (ofLex w).1 (some (ofLex w).2)
end

#print axioms exists_rows
#print axioms Samples.accounting
#print axioms bounded_items
end
end SigmaTall
