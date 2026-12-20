import SigmaQuintEventual
import SigmaTallPropagation

/-! Taking a fixed positive power of the sampling level preserves short offsets, small lists and returns. -/

namespace SigmaRoute
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constants plain)
open SigmaLookup (Small rate rate_top)
open SigmaRange (Dash)
open SigmaQuint (Offset origin here pick next node zero)
open SigmaGenericPair (variableAt)
open SigmaTri (field val source)
open SigmaPackBox (width)
variable {d k m n : ℕ} {u : Ultrafilter ℕ} {N V L J : ℕ → ℕ} {l : Tendsto N u atTop}
variable {A Q : ℕ → ℕ → ℕ} {T : Set (U u)} {x : U u}

def power (d : ℕ) (N : ℕ → ℕ) (i : ℕ) := N i ^ d

lemma top (p : 0< d) (l : Tendsto N u atTop) : Tendsto (power d N) u atTop :=
  tendsto_atTop_mono (fun i => Nat.le_self_pow p.ne' (N i)) l

lemma down (p : 0< d) (h : Dash u V J) (e : ∀ᶠ i in u,V i ≤ N i^d) : Dash u N J := by
  intro k
  filter_upwards [h (k*d),e] with i a b
  apply (Nat.pow_le_pow_iff_left p.ne').mp
  rw [←pow_mul]
  exact a.trans b

lemma short (p : 0< d) : Dash u (power d N) J ↔ Dash u N J :=
  ⟨fun h => down p h (.of_forall fun _ => le_rfl),
    fun h k => (h k).mono fun _ a => a.trans (Nat.le_self_pow p.ne' _)⟩

lemma lists {X : Type} {f : ℕ → X} (p : 0< d) :
    Small u (power d N) plain f ↔ Small u N plain f := by
  constructor
  · intro h k
    obtain ⟨B,b,r⟩ := h (k*d)
    refine ⟨fun n => B (n^d),?_,r⟩
    have t : Tendsto (fun n : ℕ => n^d) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_self_pow p.ne' _) tendsto_id
    filter_upwards [t.eventually b] with n a j
    apply (Nat.pow_le_pow_iff_left p.ne').mp
    rw [←pow_mul]
    exact a j
  intro h k
  obtain ⟨B,b,r⟩ := h k
  refine ⟨fun n => B (Nat.nthRoot d n),?_,?_⟩
  · have t : Tendsto (Nat.nthRoot d) atTop atTop := by
      apply tendsto_atTop.2
      intro n
      exact (eventually_ge_atTop (n^d)).mono fun _ a => (Nat.le_nthRoot_iff p.ne').mpr a
    filter_upwards [t.eventually b] with n a j
    exact (a j).trans ((Nat.le_self_pow p.ne' _).trans (Nat.pow_nthRoot_le (.inl p.ne')))
  filter_upwards [r] with i a
  simpa only [power,Nat.nthRoot_pow p.ne'] using a

lemma returns (p : 0< d) (h : SigmaRepeat.Returns u N A Q) :
    SigmaRepeat.Returns u (power d N) A Q := by
  intro X c e P f
  obtain ⟨a,b,s,z⟩ := h c ((lists p).mp e) P f
  refine ⟨a,b,(short p).mpr s,?_⟩
  filter_upwards [z] with i v
  exact ⟨v.1,v.2.1,v.2.2.1,congrArg (fun n => n^d) v.2.2.2.1,v.2.2.2.2⟩

#print axioms down
#print axioms short
#print axioms lists
#print axioms returns
end
end SigmaRoute
