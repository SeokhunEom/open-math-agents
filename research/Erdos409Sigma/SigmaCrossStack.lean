import SigmaCrossTriple

/-! Record saturation after adjoining both inputs. This lets the third sample use information about either preceding output. -/

namespace SigmaCross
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
open SigmaStrip
open SigmaAddCoordinate
variable {I : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a r b s : ℕ → ℕ} {x : I → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {δ : Derivation ℚ (U u) (U u)} {g : U u}

theorem append {C : ℕ → ℕ}
    (h : Covered l x d g) (p : SigmaEnvelope.Cap C)
    (t : ∀ᶠ i in u,Row (C (N i)) (a i) (r i) (b i) (s i))
    (e : ∀ᶠ i in u,N i≤ r i) (ha : Grade l (variableAt u a) 1) (n : variableAt u a∉Hull x)
    (bse : variableAt u b*variableAt u r^2∈Hull (extend x (variableAt u a)))
    (k : Fiber x (variableAt u a) δ)
    (ep : δ (variableAt u b*variableAt u r^2)=variableAt u s) :
    Saturated l (extend x (variableAt u a)) := by
  obtain ⟨w,hw⟩ := coordinates (grows h.1.ai n)
  have m := grade_small ha
  have nr : variableAt u r≠0 := (large (x:=r) l e).1
  have q : Loss u (rate N) (fun i => log (C (N i))) :=
    ⟨fun i => Real.log_nonneg (p.unit _),p.cheap l⟩
  have a' : ∀ j,terms u a r b j∈Hull (extend x (variableAt u a)) := by
    rintro (_|_)
    · exact axis (extend x (variableAt u a)) (.inr ())
    exact bse
  obtain ⟨nz,pay⟩ := chart (C:=C ∘ N) (fun _ => p.pos _) t k.own ep
  exact ⟨w,_,stack h q m hw k nr a' nz pay⟩
structure Channel (l : Tendsto N u atTop) (x : Fin 3 → U u) (q a r y : U u) : Prop
    extends Arm l x q a r where
  recover : ∀ {I : Type} [Fintype I] (w : I → U u),Saturated l w → q∈Hull w → a∈Hull w → y∈Hull w
  augment : ∀ {I : Type} [Fintype I] (w : I → U u) (δ : Derivation ℚ (U u) (U u)),
    Saturated l w → q∈Hull w → Fiber w a δ → Saturated l (extend w a)

variable {q' a' r' y p : U u} {w : Fin 3 → U u}

lemma Channel.restore (j : Channel l w q' a' r' y) (h : Saturated l x) (m : p∈Hull x)
    (t : Shift l p q') (f : Free x q' y) :
    Free x q' a' ∧ Saturated l (two x q' a') := by
  have k := t.adjoin h m j.price f.left
  have i : q'∈Hull (extend x q') := axis (extend x q') (.inr ())
  have r : Free x q' a' := ⟨f.left,fun b => f.right (j.recover _ k i b)⟩
  obtain ⟨d,g⟩ := coordinates (r.ai h.ind)
  exact ⟨r,j.augment _ _ k i (fiber g)⟩

#print axioms append
#print axioms Channel.restore
end
end SigmaCross
