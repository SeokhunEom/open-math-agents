import SigmaPadEliminate

/-! Finite table descriptions detect linear closure on all rational inputs. -/

namespace SigmaPad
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}

theorem uniform {R S : Type} {f : ℕ → R} (s : Small u N plain f) (P : R → S → Prop)
    (v : ∀ g : ℕ → S,Small u N plain g → ∀ᶠ i in u,P (f i) (g i)) :
    ∀ᶠ i in u,∀ t,P (f i) t := by
  by_contra no
  have h := Ultrafilter.eventually_not.mpr no
  push Not at h
  obtain ⟨g,m,e⟩ := SigmaTables.choose_entry (L:=fun _ a b => ¬P a b) s h
  exact Ultrafilter.eventually_not.mp e (v g m)

lemma laws (h : Relations u N Z V) : ∀ᶠ i in u, Space (V i) := by
  have o : ∀ᶠ i in u,V i 0 :=
    (h.2 (fun _ => 0) (table u N plain (fun _ _ => 0))).mp (by
      exact sum_eq_zero fun j _ => by
        change liftQ u 0 * Z j=0
        rw [map_zero,zero_mul])
  have t := uniform h.1 (fun W (e : (I → ℚ) × (I → ℚ)) =>
    W e.1 → W e.2 → W (e.1-e.2)) (by
    intro f g
    by_cases a : ∀ᶠ i in u,V i (f i).1
    · by_cases b : ∀ᶠ i in u,V i (f i).2
      · have m := (h.2 _ (g.map Prod.fst)).mpr a
        have r := (h.2 _ (g.map Prod.snd)).mpr b
        have e := (h.2 _ (g.map (fun y => y.1-y.2))).mp (by
          have q : lift u (fun i => (f i).1-(f i).2)=
              lift u (fun i => (f i).1)-lift u (fun i => (f i).2) := by
            funext j
            exact map_sub (liftQ u) (fun i => (f i).1 j) (fun i => (f i).2 j)
          rw [q,form_sub,m,r,sub_zero])
        exact e.mono fun _ w _ _ => w
      exact (Ultrafilter.eventually_not.mpr b).mono fun _ w _ d => (w d).elim
    exact (Ultrafilter.eventually_not.mpr a).mono fun _ w d => (w d).elim)
  have y := uniform h.1 (fun W (e : ℚ × (I → ℚ)) =>
    W e.2 → W (e.1 • e.2)) (by
    intro f g
    by_cases b : ∀ᶠ i in u,V i (f i).2
    · have r := (h.2 _ (g.map Prod.snd)).mpr b
      have e := (h.2 _ (g.map (fun y => y.1 • y.2))).mp (by
        have q : lift u (fun i => (f i).1 • (f i).2)=
            fun j => liftQ u (fun i => (f i).1)*lift u (fun i => (f i).2) j := by
          funext j
          exact map_mul (liftQ u) (fun i => (f i).1) (fun i => (f i).2 j)
        rw [q,show form (fun j => liftQ u (fun i => (f i).1)*lift u (fun i => (f i).2) j) Z=liftQ u (fun i => (f i).1)*form (lift u (fun i => (f i).2)) Z from
          (by simp only [form,mul_sum,mul_assoc]),r,mul_zero])
      exact e.mono fun _ w _ => w
    exact (Ultrafilter.eventually_not.mpr b).mono fun _ w d => (w d).elim)
  filter_upwards [o,t,y] with i a b c
  exact ⟨a,fun {e f} => b (e,f),fun d {g} => c (d,g)⟩

#print axioms uniform
#print axioms laws
end
end SigmaPad
