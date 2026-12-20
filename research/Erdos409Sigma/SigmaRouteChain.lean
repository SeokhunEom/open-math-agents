import SigmaRouteField

/-! Keep the prime lower bound separate from the upper bound on the values along a chain. -/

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

def Chain (M B n : ℕ) (a q : ℕ → ℕ) : Prop :=
  (∀ i≤ n,(a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
    q i%3=2 ∧ M < a i ∧ M < q i ∧ a i * q i^2 ≤ B) ∧
  (∀ i< n, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))

variable {M B : ℕ} {a q : ℕ → ℕ}

lemma Chain.shrink {m b j : ℕ} (h : Chain M B n a q) (e : m≤ M) (r : B≤ b) (t : j≤ n) :
    Chain m b j a q := by
  refine ⟨fun i g => ?_,fun i g => h.2 i (g.trans_le t)⟩
  obtain ⟨p,s,u,y,z,v,f⟩ := h.1 i (g.trans t)
  exact ⟨p,s,u,y,e.trans_lt z,e.trans_lt v,f.trans r⟩

lemma Chain.cell (h : Chain M B (n+1) a q) (m : 256≤ M) (r : 3*d+1≤ M) (b : B≤ M^d) :
    SigmaTall.Cell d M (q n) (a n) (q (n+1)) (a (n+1)) := by
  obtain ⟨pa,pq,g,_,_,m₁,v⟩ := h.1 n (Nat.le_succ _)
  obtain ⟨pb,pr,_,_,_,m₂,_⟩ := h.1 (n+1) le_rfl
  refine ⟨r,m,pq,pa,pr,pb.pos,g.symm,m₁,m₂,v.trans b,?_⟩
  apply Nat.add_right_cancel (m := 1)
  rw [h.2 n (Nat.lt_succ_self n)]
  unfold SigmaRank.nextVal
  ring

abbrev limit (N : ℕ → ℕ) (d : ℕ) := width (2*d) N

structure Captures (l : Tendsto N u atTop) (A Q : ℕ → ℕ → ℕ) (T : Set (U u)) : Prop where
  finite : T.Finite
  natural : ∀ x∈T,SigmaBox.Natural u N x
  initial : variableAt u (origin A Q)∈field l T
  step : ∀ j : Offset u N,node A Q j∈field l T → here Q j∈field l T ∧
    here A j∈field l T ∧ source u (next Q) (next A) j∈field l T

structure Window (u : Ultrafilter ℕ) (N : ℕ → ℕ) (d : ℕ) (A Q : ℕ → ℕ → ℕ) : Prop where
  pos : 0< d
  chain : ∀ j : Offset u N,∀ᶠ i in u,Chain (limit N d i) (N i^5) (j.val i+1) (A i) (Q i)
  captures : ∀ l : Tendsto N u atTop,∃ T,Captures l A Q T

lemma rootBound (p : 0< d) (v : 4*d≤ k) (l : Tendsto N u atTop) :
    ∀ᶠ i in u,width k N i^2 ≤ limit N d i := by
  have z : k≠0 := by omega
  filter_upwards [(SigmaPackBox.wide l z).eventually (eventually_ge_atTop 1)] with i g
  apply (Nat.le_nthRoot_iff (show 2*d≠0 by omega)).mpr
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right g (by omega)).trans (Nat.pow_nthRoot_le (.inl z))

#print axioms Chain.shrink
#print axioms Chain.cell
#print axioms rootBound
end
end SigmaRoute
