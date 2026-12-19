import SigmaTriSaturation
import SigmaUltralogAffineAll

/-! Both marked coordinates and the next state stay in the finite algebraic closure whenever the current state does. -/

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
variable {e : Samples u v V f T t}
open SigmaGenericPair (variableAt)
variable {Q A₀ Y B : I → ℕ → ℕ}

lemma Series.eq (h : Series u V L r Q A₀ Y B) (j) :
    source u Y B j=nextVal (val u Q j) (val u A₀ j) := by
  have o : SigmaUltralog.N u (fun _ => 1)=1 := by
    unfold SigmaUltralog.N
    simp only [Nat.cast_one]
    exact map_one (liftQ u)
  change SigmaUltralog.N u (B j) * SigmaUltralog.N u (Y j)^2 =
    nextVal (SigmaUltralog.N u (Q j)) (SigmaUltralog.N u (A₀ j))
  have t : ∀ᶠ n in u,B j n*Y j n^2=nextVal (Q j n) (A₀ j n) :=
    (h.cell j).mono fun _ w => w.eq
  rw [←SigmaRank.eval_state,SigmaUltralog.N_eq t]
  simp only [nextVal,sq,N_mul,N_add,o]

structure Closed (l : Tendsto V u atTop) (r : ℕ → ℕ) (Q A Y B : I → ℕ → ℕ) (T : Set (U u)) :
    Prop where
  finite : T.Finite
  sub : T ⊆ insert (variableAt u r) (Set.range (val u Q))
  count : T.ncard ≤ 6
  initial : variableAt u r ∈ field l T
  step : ∀ j,source u Q A j∈field l T → val u Q j∈field l T ∧
    val u A j∈field l T ∧ source u Y B j∈field l T

theorem Series.closed (l : Tendsto V u atTop) (h : Series u V L r Q A₀ Y B) :
    ∃ T,Closed l r Q A₀ Y B T := by
  obtain ⟨T,t,s,e,c,w⟩ := h.saturated l
  refine ⟨T,t,s,c,le_acl _ (subset_adjoin _ _ e),?_⟩
  intro j m
  have q := w j m
  have a := h.both l m q
  refine ⟨q,a,?_⟩
  rw [h.eq j]
  unfold nextVal
  simp only [sq]
  exact add_mem (add_mem (mul_mem a (add_mem (add_mem (mul_mem q q) q)
    (one_mem _))) (mul_mem q q)) q

#print axioms Series.eq
#print axioms Series.closed
end
end SigmaTri
