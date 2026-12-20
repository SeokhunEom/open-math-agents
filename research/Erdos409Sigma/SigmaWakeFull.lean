import SigmaWakeGain
import SigmaWakeAssembly

/-! A new factor in any admissible polynomial transition earns a full unit. -/

namespace SigmaWake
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
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes mapped_scalar)
open SigmaPitch (Pays)
open Polynomial
variable {P : ℚ[X]} {R K : Type} [Field R] [CharZero R] [CommRing K] [Algebra ℚ K]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {T A W : K}
variable {H : IntermediateField ℚ (U u)} {s : U u}
variable (g : Transition u M w k P q a y b)
include g

lemma Transition.earns (l : Tendsto M u atTop) (a₀ : N u a∈H) (q₀ : N u q∈H)
    (f : D (N u a*N u q^k)=0) (z : D (N u q)=N u q) :
    Earns M H D 1 := by
  obtain ⟨t,d,j,n,p⟩ := g.gain l a₀ q₀ f z
  have h : ld D (N u q)=1 := by rw [ld,z,div_self g.qnz]
  have e : ld D (N u a)=-(k:U u) := by rw [ld,g.motion f z,mul_div_cancel_right₀ _ g.anz]
  have k₀ : -(k:U u)≠0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr g.power.ne')
  let y₀ := charts (N u q) (N u a) t
  have eq : (fun i => ld D (y₀ i))=charts (1:U u) (-k) (ld D t) := by
    funext i
    rcases i with _|(_|_|_) <;> simp only [y₀,charts,h,e]
  refine ⟨y₀,?_,?_,?_,?_⟩
  · rintro (_|(_|_|_)) <;> simp only [y₀,charts] <;> assumption
  · rintro (_|(_|_|_)) <;> simp only [y₀,charts] <;> first | exact j | exact g.qnz | exact g.anz
  · rintro (_|(_|_|_)) <;> simp only [y₀,charts,h,e] <;> first | exact n | exact one_ne_zero | exact k₀
  rw [eq]
  filter_upwards [g.assemble p,g.high,l.eventually (eventually_gt_atTop 0)] with i b o m
  refine ⟨_,?_,b⟩
  rw [one_mul]
  exact Real.log_le_log (by exact_mod_cast m) (by exact_mod_cast o)

theorem Transition.full (l : Tendsto M u atTop) (e : N u a*N u q^k∈E.acl)
    (t : N u q∉E.acl) : Full l E := by
  obtain ⟨D,f,z⟩ := SigmaReef.locate t
  obtain ⟨i,j⟩ := g.fixed e f
  exact ⟨_,(g.sizes l).1,g.qnz,zero_le_one,D,f,z,g.earns l i (enters E _) j z⟩

#print axioms Transition.earns
#print axioms Transition.full
end
end SigmaWake
