import SigmaSailChoose

/-! Sample a level and a start, retaining the density needed for arbitrary subpower shifts. -/

namespace SigmaSail
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad)
variable {u : Ultrafilter ℕ} {M H K J x p : ℕ → ℕ}
open SigmaTables (plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
variable {m : ℕ → ℕ}

structure Sample (u : Ultrafilter ℕ) (x M H K p : ℕ → ℕ) : Prop where
  chain : Chain x
  top : Tendsto M u atTop
  full : Full u M
  long : Tendsto H u atTop
  tight : Tendsto K u atTop
  scale : ∀ i,M i=H i^K i
  inject : ∀ i j,M i=M j → p i=p j → i=j
  runs : ∀ᶠ i in u,Run (M i) (H i^(K i+16)) (H i) x (p i)

lemma sample (s : Chain x) (r : Returns x) :
    ∃ (u : Ultrafilter ℕ) (M H K p : ℕ → ℕ),Sample u x M H K p := by
  obtain ⟨M,H,K,J,d,h,k,g⟩ := choose s r
  obtain ⟨u,t,v,f⟩ := SigmaDense.sample (dense d g)
  have p : Tendsto first u atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [v.eventually (eventually_ge_atTop (M j))] with i e
    exact d.le_iff_le.mp e
  refine ⟨u,M ∘ first,H ∘ first,K ∘ first,pos,s,v,f,
    tendsto_atTop_mono' _ (.of_forall fun i => (h (first i)).le) p,
    tendsto_atTop_mono' _ (.of_forall fun i => (k (first i)).le) p,
    fun i => (g (first i)).1,?_,?_⟩
  · intro i j a b
    have e : first i=first j := d.injective a
    calc i = Nat.pair (first i) (pos i) := (Nat.pair_unpair i).symm
         _ = Nat.pair (first j) (pos j) := by rw [e,b]
         _ = j := Nat.pair_unpair j
  filter_upwards [Ultrafilter.mem_coe.mpr t] with i e
  simp only [selections,Set.mem_ofPred_eq,starts,mem_filter] at e
  exact e.2.2

lemma Sample.short (s : Sample u x M H K p) : Dash u M H := by
  intro d
  filter_upwards [s.tight.eventually (eventually_ge_atTop d),s.long.eventually (eventually_gt_atTop 0)]
    with i b t
  rw [s.scale]
  exact Nat.pow_le_pow_right t b

lemma Sample.wide (s : Sample u x M H K p) (d : Small u M plain m) :
    Broad u M (fun i => x (p i+m i)) := by
  refine SigmaGaps.broad s.full (SigmaRange.base u M) s.top (.of_forall fun _ => le_rfl) d
    (P:=fun _ => True) (.of_forall fun _ => trivial) ?_
  intro i j _ _ a b c
  apply s.inject _ _ a
  have e := s.chain.inc.injective c
  omega

#print axioms Sample
#print axioms sample
#print axioms Sample.short
#print axioms Sample.wide
end
end SigmaSail
