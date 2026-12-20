import SigmaPinOffer

/-! The actual successor passes the finite tests and the direction test, even for a listed prime root. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}
open SigmaPackBox (Low Fit width)
open SigmaTri (field)
open SigmaQuint (Window origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next Captures zero)
variable {I : Type} {Z : I → U u}
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}
open SigmaLookup (Small)
open SigmaProbes (sample lift form tables determined)
variable [Fintype I] {o y₁ y₂ : ℕ → I → ℚ} {r : ℕ → ℚ}
open SigmaProbes (Fresh)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaProbes (equation)
open SigmaForecast (Source Tested point readAt InBox transition)
variable {b m : ℕ} {C : ℕ → Machine I b} {e f g : ℕ → Duo I}
open SigmaRange (Dash)
variable {a₀ : ℕ → ℕ}

lemma Frame.trueNext (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (v : Source l (box N) m Z) (s : Setup l (box N) m Z C)
    (a : Small u N plain e) (h : state Z e=point u A Q j.val) :
    ∃ f : ℕ → Duo I,Small u N plain f ∧ state Z f=point u A Q (inc l j).val ∧
      ∀ᶠ i in u,Allows (limit N d i) (C i) (e i) (f i) := by
  obtain ⟨f,t,p,y,out⟩ := s.offer (z.future w v a h)
  have eq : transition (state Z e) (state Z f) := by
    rw [h,p]
    exact hop (j:=j) (j':=inc l j) l w fun _ => rfl
  have r : form (lift u (fun i => (f i).2)) Z = variableAt u (pick Q (inc l j)) :=
    congrArg Prod.snd p
  have q := passed z.free (t.map Prod.snd) (s.listed.map Machine.one) s.one r out
    (primes w (inc l j)).2.2
  refine ⟨f,t,p,?_⟩
  filter_upwards [y,q,(s.transfer a t).mp eq] with i c o a₁
  exact ⟨c.1,c.2,o,a₁⟩

#print axioms Frame.trueNext
end
end SigmaPin
