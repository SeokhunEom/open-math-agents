import SigmaTallSamples
import SigmaTablesSurface
import SigmaDoubleFiberPacket

/-! Select a nonconcentrated packet after choosing finitely many algebraic coefficients. -/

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

theorem finite_base {r : U u} {x a : (Step width) → U u} (l : Tendsto V u atTop)
    (h : ∀ i,IsAlgebraic (adjoin (constants l) (insert r (x '' Set.Iio i))) (a i*x i^2)) :
    ∃ T : Set (U u), T.Finite ∧ T ⊆ constants l ∧ triangular T r x a := by
  choose B b uB t using fun i => finite_mem
    ((base_iff (K:=constantField l) (A:=insert r (x '' Set.Iio i)) (x:=a i*x i^2)).mp (h i))
  let T := (⋃ i,B i) ∩ (constants l : Set (U u))
  refine ⟨T,(Set.finite_iUnion b).inter_of_left _,Set.inter_subset_right,?_⟩
  intro i
  have s : B i ⊆ history T r x i := by
    intro c e
    rcases uB i e with g|g
    · exact .inl ⟨Set.mem_iUnion_of_mem i e,g⟩
    exact .inr g
  exact acl_mono (adjoin.mono ℚ _ _ s) (mem_acl.mpr (t i))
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

set_option maxHeartbeats 600000 in
theorem packets (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (a : Broad u V f) (s : Small u V plain c) (b : ∀ᶠ i in u,∀ j,f i j< V i^(width+1)) :
    Packets u V f c := by
  intro X w d
  obtain ⟨n,e,j,R,t,p,h,_,size,z⟩ := SigmaDouble.fiber_packet g a s b w 1 d 2 1
  have m : Fintype.card R≠0 := by
    intro x
    rw [x] at size
    norm_num at size
    omega
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero m
  let E : Fin (k+1) ≃ R := (Fintype.equivFinOfCardEq eq).symm
  let F := fun i => p (E i)
  have level (i) : V (F i)=n := (h (E i)).2
  have same (i) : c (F i)=j := (h (E i)).1.2
  exact ⟨(d,⟨k,F⟩),⟨fun i j => (level i).trans (level j).symm,
    fun i j => (same i).trans (same j).symm,SigmaDouble.relabel E (f ∘ p) z⟩,rfl,fun i => (h (E i)).1.1⟩
end

#print axioms finite_base
#print axioms packets
end
end SigmaTall
