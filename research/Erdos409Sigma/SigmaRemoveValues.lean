import SigmaRemoveGraphs

/-! At a broad index the size estimates for a listed short path hold after removing the exceptional pairs. -/

namespace SigmaRemove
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaRewind (Series Center Middle)
variable {s : Series u N}
open SigmaTurning (Frame total)
open SigmaRigidPaths (Matches)
variable {h : ℕ} {L : Finset (ℕ → Frame)} {T Y : ℕ → ℕ} {K : ℕ → ℕ}

set_option exponentiation.threshold 512 in
lemma values (t : Track u N) (v : ℤ) (l : Tendsto N u atTop) (d : ¬t.pure l v)
    (f : ¬Small u N plain (t.lowest v)) :
    ∃ W : ℕ → Finset (Polynomial ℚ),(∀ᶠ n in atTop,(W n).card^400≤n ∧
      ∀ P∈W n,P.natDegree=4) ∧
      ∀ᶠ i in u,SigmaStateList.Mark (N i) (W (N i)) (t.Q v i) (t.A v i) := by
  obtain ⟨L,z,b⟩ := graph t v l d f
  obtain ⟨m,h⟩ := eventually_atTop.mp ((SigmaShapeBounds.short 160 (by decide)).and
    (z.and (eventually_ge_atTop ((2*(3+1))^(3*160)))))
  choose! J r y using fun n (a : m≤n) => SigmaShapeBounds.multiple (h n a).1 (by decide) 3 (L n)
  have h₀ : ∀ᶠ n in atTop,(J n).card^(479+1)≤n^479 := by
    filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with n p g
    exact SigmaShapeBounds.count g (by decide) (h n p).2.2 (h n p).2.1 (r n p)
  refine ⟨fun n => polys (L n),?_,?_⟩
  · filter_upwards [z] with n e
    refine ⟨(Nat.pow_le_pow_left (polys_card _) _).trans ?_,fun _ q => (mem_filter.mp q).2⟩
    rcases (L n).card.eq_zero_or_pos with u|u
    · rw [u,Nat.zero_pow (by decide)];exact Nat.zero_le _
    exact (Nat.pow_le_pow_right u (by decide : 400≤480)).trans e
  have g := (t.cap v).square l ((t.single v).mono fun _ k => k.1.pos)
    ((t.single v).mono fun _ k => k.2.1.pos)
  filter_upwards [g,b,l.eventually (eventually_ge_atTop 2),t.pairs v 479 J h₀,
    l.eventually (eventually_ge_atTop m)] with i w a c u x
  have s := y (N i) x _ _ a u
  simpa only [suffix,Nat.cast_zero,add_zero] using! mark c (by
    simpa only [suffix,Nat.cast_zero,add_zero] using! w) s

#print axioms values
end
end SigmaRemove
