import SigmaPitchMenu

/-! Reuse all earlier single and double rows in the same estimate. -/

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
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
open SigmaSpin (input fixedPart)
open SigmaContact (output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaCargo (Pair)
open SigmaSpin (Room)
variable {M : ℕ → ℕ} {k : ℕ}
open IntermediateField
variable {J J' : Type} {E : IntermediateField ℚ (U u)}
variable {t : U u}
variable {d : ℕ → ℕ}

lemma classic (h : ∀ᶠ i in u,SigmaAccord.Row k (M i) (q i) (a i) (d i) (y i) (b i))
    (hq : N u q∈E) (ha : N u a∈E) (hd : N u d∈E) :
    Menu (Charts k) E (N u q) (N u a*N u q) (N u d) y := by
  let f : SigmaAccord.Chart k → U u := SigmaAccord.point (N u q) (N u a) (N u d)
  let g : SigmaAccord.Chart k → U u := SigmaAccord.factor (N u q) (N u a) (N u d)
  have e (j : SigmaAccord.Chart k) :
      ∀ᶠ i in u,SigmaAccord.point (q i:ℚ) (a i) (d i) j=(f j).rep i ∧
        SigmaAccord.factor (q i:ℚ) (a i) (d i) j=(g j).rep i :=
    (mk_eq_iff.mp (SigmaAccord.transport_point (u:=u) (φ:=RingHom.id (U u))
      (s:=fun n => (q n:ℚ)) (t:=fun n => (a n:ℚ)) (f:=fun n => (d n:ℚ))
      (x:=N u q) (a:=N u a) (d:=N u d) rfl rfl rfl j).symm).and
    (mk_eq_iff.mp (SigmaAccord.transport_factor (u:=u) (φ:=RingHom.id (U u))
      (s:=fun n => (q n:ℚ)) (t:=fun n => (a n:ℚ)) (f:=fun n => (d n:ℚ))
      (x:=N u q) (a:=N u a) (d:=N u d) rfl rfl rfl j).symm)
  have n (j) : f j≠0 ∧ g j≠0 := by
    apply And.intro
    · rw [←mk_rep (f j)]
      exact mk_ne_zero.mpr ((h.and (e j)).mono fun _ v => v.2.1 ▸ v.1.point_ne j)
    rw [←mk_rep (g j)]
    exact mk_ne_zero.mpr ((h.and (e j)).mono fun _ v => v.2.2 ▸ v.1.factor_ne j)
  refine Menu.convert (J:=SigmaAccord.Chart k) ?_ (Sum.elim id (fun _ => .base)) (fun j => ⟨.inl j,rfl⟩)
  refine ⟨f,g,SigmaAccord.contains hq ha hd,fun j => (n j).1,fun j => (n j).2,
    fun δ p v => SigmaAccord.diff_point δ (fun j => (n j).1) p v,?_⟩
  filter_upwards [h,eventually_all.mpr e] with i t w
  refine ⟨_,earnings (y i),fun v => ?_⟩
  cases v with
  | fin v =>
    obtain ⟨j,c⟩ := t.price v
    exact ⟨j,by rw [at_prime,←(w j).1,←(w j).2];exact c⟩
  | inf v =>
    refine ⟨.base,?_⟩
    rw [at_infinity,zero_add,←(w .base).2,SigmaAccord.factor,map_one,Real.log_one]
    exact penalty_le ..

#print axioms classic
end
end SigmaPitch
