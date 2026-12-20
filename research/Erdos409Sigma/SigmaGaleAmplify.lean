import SigmaGaleLimit

/-! For a broad argument, a shifted chart cannot be profitable when its offset has sufficiently few choices. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}

theorem amplify (b : Seed l a) (h : T.Finite) (inc : T⊆constants l)
    (e : Cheap m) (p : ∀ i,r i≤ m (V i)) (s : ∀ᶠ n in atTop,m n≤ n^6)
    (f : Charts T (N u a) Y (N u (m ∘ V)) (N u r) W P) (d : 0<ε)
    (z : Benefit V (pair Y W) (rates (N u a) (N u (m ∘ V)) W Y (P Y)) ε) : False := by
  obtain ⟨v,t,o⟩ := select b h inc e p
  have w : ∀ x∈shared T V m r,x∈small (rate_top l) := by
    rintro _ (rfl|rfl|k)
    · exact SigmaDouble.nat_small (a:=m ∘ V) (k:=6) l (l.eventually s)
    · exact SigmaDouble.nat_small (a:=r) (k:=6) l ((l.eventually s).mono fun i t => (p i).trans t)
    exact (SigmaTables.mem_constants.mp (inc k)).1
  obtain ⟨A,a₀,s,ai,sm,y⟩ := named o l ((h.insert _).insert _) w
  obtain ⟨C,c⟩ := bill (o.top l) sm ai.ne_zero
  obtain ⟨k,bk⟩ := exists_nat_gt ((C+1)/ε)
  obtain ⟨g,v₀⟩ := o.independent ai k
  obtain ⟨D,co⟩ := coordinates v₀
  have j : C+1 ≤ (Fintype.card (Fin k):ℝ)*ε := by
    rw [Fintype.card_fin]
    exact ((div_lt_iff₀ d).mp bk).le
  have m₀ : Model T (N u a) P (maps o g) (Z v s) (axisAt a v g) D :=
    ⟨co,fun i => pull_at (o.projects (g i)) a,
      fun i _ d => y (g i) _ (Or.inr (Or.inr d)),f.fix,f.axis⟩
  refine limit (o.top l) m₀ f (fun i => y (g i) _ (Or.inl rfl))
    (fun i => y (g i) _ (Or.inr (Or.inl rfl))) ?_ c j (fun i => project o z (g i))
  rintro (i|i)
  · exact sm i
  exact o.bound l b g i

#print axioms amplify
end
end SigmaGale
