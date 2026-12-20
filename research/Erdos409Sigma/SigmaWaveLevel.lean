import SigmaWaveIndex

/-! Encode a short label with two-sided polynomial control. -/

namespace SigmaWave
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain constants)
open SigmaLookup (lookup Short Small mem_lookup)
open SigmaGenericPair (variableAt)
open SigmaWidePath (Tables)
variable {u : Ultrafilter ℕ} {M L R : ℕ → ℕ} {l : Tendsto M u atTop}
variable {X : Type} {f : ℕ → X} {k : ℕ} {C : ℕ → Finset ℕ} {j n : ℕ}
variable {r : Tendsto R u atTop}

structure Level (u : Ultrafilter ℕ) (M L R : ℕ → ℕ) : Prop where
  lower : ∀ᶠ i in u,M i^2≤ R i
  bound : ∀ᶠ i in u,R i≤ M i^6
  up : ∃ e : ℕ → ℕ → ℕ,∀ᶠ i in u,e (M i) (L i)=R i
  down : ∃ d : ℕ → ℕ × ℕ,∀ᶠ i in u,d (R i)=(M i,L i)

lemma Level.exists (l : Tendsto M u atTop) (s : Short (k+1) u M L) :
    ∃ R,Level u M L R := by
  obtain ⟨C,t,v⟩ := SigmaShortRank.down s (Nat.succ_pos k)
  refine ⟨fun i => encode C (M i) (L i),.of_forall (fun _ => Nat.left_le_pair _ _),?_,
    ⟨encode C,.of_forall fun _ => rfl⟩,⟨decode C,v.mono fun _ h => decode_encode h⟩⟩
  filter_upwards [l.eventually (eventually_ge_atTop 2),l.eventually t] with i a b
  exact upper (C:=C) a (by simpa using b) _

lemma Level.top (h : Level u M L R) (l : Tendsto M u atTop) : Tendsto R u atTop := by
  refine tendsto_atTop_mono' _ ?_ l
  filter_upwards [h.lower] with i v using (Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans v

#print axioms Level.exists
#print axioms Level.top
end
end SigmaWave
