import SigmaLogOrbit

/-! Adjoin an independent coordinate whose positive difference from a known quantity has negligible logarithmic size. -/

namespace SigmaStrip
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
open SigmaAddCoordinate
variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {N t : ℕ → ℕ}
variable {l : Tendsto N u atTop} {x : I → U u} {p y : U u}

lemma strip_price {t : ℕ} (h : 0 < t) :
    Pays (log t) (fun (_ _ : Unit) => (t:ℚ)) (fun _ => 1/(t:ℚ)) := by
  intro v
  cases v with
  | fin v =>
    simp only [arch_eq_zero (v:=Place.fin v) (by intro e;cases e),neg_zero]
    refine ⟨(),?_⟩
    have e := SigmaExcess.initial (r:=1) v h (by simp)
    rw [Nat.cast_one] at e
    exact e
  | inf v =>
    refine ⟨(),SigmaTripleCharts.infinite (by positivity : 0 < (t:ℝ)) ?_ v _⟩
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,←mul_div_assoc,mul_one,
      div_self (by positivity : (t:ℝ) ≠ 0)]

lemma strip_paid (p : ∀ᶠ i in u, 0 < t i) (D : Derivation ℚ (U u) (U u))
    (e : D (variableAt u t)=1) :
    Paid (fun i => log (t i)) (1:U u) (fun (_ _ : Unit) => variableAt u t)
      (fun _ => D (variableAt u t)/variableAt u t) := by
  apply paid (f:=fun i (_ _ : Unit) => (t i:ℚ)) (y:=fun i (_ : Unit) => 1/(t i:ℚ))
    (fun _ _ => rfl) _ (p.mono fun _ m => strip_price m)
  intro _
  rw [e,one_mul]
  change liftQ u ((1:ℕ → ℚ)/castSeq t) = _
  rw [show liftQ u ((1:ℕ → ℚ)/castSeq t)=liftQ u 1/liftQ u (castSeq t) from mk_div _ _,map_one]
  rfl

def Shift (_l : Tendsto N u atTop) (p y : U u) :=
  ∃ t : ℕ → ℕ, (∀ᶠ i in u, 0 < t i) ∧ Tiny u (rate N) (fun i => log (t i)) ∧
    y - p = variableAt u t

theorem Shift.adjoin (a : Shift l p y) (h : Saturated l x) (b : p∈Hull x)
    (m : Grade l y 1) (n : y∉Hull x) : Saturated l (extend x y) := by
  obtain ⟨t,pos,s,ht⟩ := a
  obtain ⟨d,g,k⟩ := h
  obtain ⟨w,j⟩ := coordinates (grows k.1.ai n)
  have v := fiber j
  have ct : Loss u (rate N) (fun i => log (t i)) := by
    refine ⟨fun i => ?_,s⟩
    by_cases q : t i=0
    · simp [q]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr q)
  have nt : variableAt u t∈Hull (extend x y) := by
    rw [←ht]
    exact sub_mem (axis (extend x y) (.inr ())) (inc b)
  have dt : w (.inr ()) (variableAt u t)=1 := by
    rw [←ht,map_sub,v.own,v.zero b,sub_zero]
  exact ⟨w,g*1,stack k ct (grade_small m) j v one_ne_zero (fun (_ : Unit) => nt)
    (fun _ => ne_of_eq_of_ne dt one_ne_zero) (strip_paid pos _ dt)⟩

#print axioms strip_price
#print axioms strip_paid
#print axioms Shift.adjoin
end
end SigmaStrip
