import SigmaTriFinite
import SigmaDoubleFiberPacket

/-! Prune the broad initial family inside a common table fiber to achieve any specified polynomial degree. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → Slot → ℕ} {t : ℕ → Sample}

set_option maxHeartbeats 600000 in
theorem packets (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (a : Broad u V f) (s : Small u V plain c) (b : ∀ᶠ i in u,∀ j,f i j< V i^6) :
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

#print axioms packets
end
end SigmaTri
