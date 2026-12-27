import SigmaGroinScarce

/-! A residue label on the start point forces the next return to skip
at least the requested subpower radius. Thus the sampled rough block
also extends uniformly to the left, even after projection. -/

namespace SigmaGroin
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaHarbour (Sample Bundle)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaSail (All)
open SigmaQuint (Offset)
open SigmaTri (Choice first index cl)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad plain)
open SigmaDahlia (Capture transport)
open SigmaMooring (Safe Free Two Recovered Part)
open SigmaReef (Single Triples Full)
open SigmaWake (N_pow)
open SigmaQuota (line enters)
open SigmaFerry (Fresh)
open IntermediateField hiding normal
variable {u v : Ultrafilter ℕ} {V H K p x m M a q r s y b X Y : ℕ → ℕ}
variable {l : Tendsto M u atTop} {ε : ℝ} {d k : ℕ}
variable {E F : IntermediateField ℚ (U u)}

open SigmaHeavy (Rough)
open SigmaGaps (shorter)

def Around (x : ℕ → ℕ) (M K H p j : ℕ) :=
  K+j≤ p ∧ p+j≤ K+M+H ∧ ∀ i,p≤ i+j → i≤ p+j → Rough M (x i) ∧ x i≤ M^9

theorem around (s : Sample u x M H K p) (r : Dash u M m) :
    ∀ᶠ i in u,Around x (M i) (K i) (H i) (p i) (m i) := by
  by_contra z
  have w := Ultrafilter.eventually_not.mpr z
  let a i := p i%(m i+1)
  have d : Dash u M a := r.mono (.of_forall fun i =>
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
  obtain ⟨h,f,g,b⟩ := s.returns ((r.small s.top).pair (d.small s.top)) w
  obtain ⟨i,⟨e,c,o,j,k⟩,y,t,v⟩ := (b.and (s.band.and
    (s.run.and (shorter s.long (s.shrink (g.add r s.top)))))).exists
  have rm : m (f i)=m i := congrArg Prod.fst j
  have ra : a (f i)=a i := congrArg Prod.snd j
  unfold a at ra
  rw [rm,k] at ra
  have h₀ : m i+1∣h i := by
    have u : Nat.ModEq (m i+1) (p i) (p i+h i) := ra.symm
    simpa only [Nat.add_sub_cancel_left] using u.dvd'
  have y₀ := Nat.le_of_dvd e h₀
  have eq : H (f i)=H i := by
    obtain ⟨d₀,v₀,b₀⟩ := s.scale
    apply (Nat.pow_left_inj v₀.ne').mp
    rw [←b₀,←b₀]
    exact o
  have u₀ := s.same (f i) i o
  rw [Pi.add_apply] at v
  apply c
  rw [o,u₀,eq,k,rm]
  refine ⟨by omega,by omega,?_⟩
  intro n j z
  have a₀ := t (n-p i) (by omega)
  rwa [Nat.add_sub_of_le (by omega : p i≤ n)] at a₀

theorem radius (s : Sample u x M H K p) :
    ∃ k : ℕ,∀ᶠ i in u,∀ j : ℕ,j^(k+1)≤ M i → Around x (M i) (K i) (H i) (p i) j :=
  SigmaRepeat.power s.top fun _ t => around s t

lemma Around.shift {x : ℕ → ℕ} {M K H p j n : ℕ}
    (a : Around x M K H p (n+j)) : Around x M K H (p+n) j := by
  obtain ⟨b,c,w⟩ := a
  exact ⟨by omega,by omega,fun i h d => w i (by omega) (by omega)⟩

lemma shifted (s : Sample u x M H K p) (r : Dash u M m) :
    ∃ k : ℕ,∀ᶠ i in u,∀ j : ℕ,j^(k+1)≤ M i →
      Around x (M i) (K i) (H i) (p i+m i) j :=
  SigmaRepeat.power s.top fun _ t => (around s (r.add t s.top)).mono fun _ h => h.shift

lemma wide (s : Sample u x M H K p) (r : Dash u M m) : Broad u M (current x p m) := by
  refine SigmaGaps.broad s.full (SigmaRange.base u M) s.top (.of_forall fun _ => le_rfl)
    (r.small s.top) (P:=fun _ => True) (.of_forall fun _ => trivial) ?_
  intro i j _ _ a b c
  apply s.inject _ _ a
  have e := s.chain.inc.injective c
  omega

lemma possible (s : Sample u x M H K p) (r : Dash u M m) :
    ∀ᶠ i in u,Possible (M i) (current x p m i) (after x p m i) := by
  filter_upwards [SigmaHarbour.shapes s r,SigmaHarbour.shapes s (r.succ s.top),
    s.walk r,s.walk (r.succ s.top),s.top.eventually (eventually_ge_atTop 256)] with i a b c e d
  refine adjacent (i:=p i+m i) s.chain d c.2 ?_ a ?_
  · rw [add_assoc];exact e.2
  rw [add_assoc];exact b

#print axioms Around
#print axioms around
#print axioms radius
#print axioms Around.shift
#print axioms shifted
#print axioms wide
#print axioms possible

end
end SigmaGroin

