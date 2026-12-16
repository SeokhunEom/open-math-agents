import SigmaStripUniform

/-! The common box may be replaced by a single bound on the heights of the first six source rows. -/

namespace SigmaStripCover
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
open SigmaStrip (Probe complexity Pass)
open SigmaStripSample (Spread)
open SigmaGenericPair (Diffuse)
open SigmaSieve (Chain)

variable {n m d b e k w : ℕ} {E F : Finset Pair} {V W : Set Pair}
variable {X Y : Set ℕ} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}
variable {j : ℕ}

lemma box {n d : ℕ} (p : 0<d) (l : 2^(2*d) ≤ n) :
    ∃ b,0<b ∧ b^d ≤ n ∧ ∀ x : ℕ,(n^2*x)^(2*d) ≤ n^(3*(2*d)+1) → x ≤ b*n := by
  have hn : 0<n := lt_of_lt_of_le (by positivity) l
  let f (t : ℕ) := t^(2*d) ≤ n
  let v := Nat.findGreatest f n
  have fv : v^(2*d) ≤ n :=
    Nat.findGreatest_spec (P:=f) (show 1 ≤ n from hn) (by simpa [f] using (show 1 ≤ n from hn))
  have vp : 1 ≤ v :=
    Nat.le_findGreatest (P:=f) (show 1 ≤ n from hn) (by simpa [f] using (show 1 ≤ n from hn))
  have u : (2*v)^d ≤ n := by
    have h : ((2*v)^d)^2 ≤ n^2 := by
      rw [←pow_mul,Nat.mul_comm d 2,mul_pow,sq n]
      exact Nat.mul_le_mul l fv
    exact le_of_not_gt fun t => h.not_gt (Nat.pow_lt_pow_left t (by decide))
  refine ⟨2*v,by omega,u,?_⟩
  intro x h
  have y : (x/n)^(2*d) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(n^3)^(2*d) by positivity)
    rw [←mul_pow,pow_succ n 2,mul_assoc (n^2) n (x/n)]
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_div_le x n)) _).trans
    rwa [pow_succ n (3*(2*d)),pow_mul n 3,pow_succ n 2] at h
  have z : x/n ≤ v := Nat.le_findGreatest (P:=f)
    ((Nat.le_self_pow (by omega : 2*d ≠ 0) _).trans y) y
  have h' : x < (x/n+1)*n := (Nat.div_lt_iff_lt_mul hn).1 (Nat.lt_succ_self _)
  exact h'.le.trans (Nat.mul_le_mul_right _ (by omega))

def Target (d n : ℕ) :=
  ∃ (E : Finset Pair) (V : Set Pair), E.card^100 ≤ n^99 ∧ Narrow n d V ∧
    ∀ a q : ℕ → ℕ, Chain n 6 a q → (∀ j≤5,(a j*q j^2)^d≤n^(3*d+1)) →
      ∃ j≤3,Mark E V (q j) (a j)

lemma small (h : E.card^50 ≤ d*n^49) (y : d^2 ≤ n) : E.card^100 ≤ n^99 := by
  calc
    _ = (E.card^50)^2 := by rw [←pow_mul]
    _ ≤ (d*n^49)^2 := Nat.pow_le_pow_left h _
    _ = d^2*n^98 := by rw [mul_pow,←pow_mul]
    _ ≤ n*n^98 := Nat.mul_le_mul_right _ y
    _ = n^99 := by rw [mul_comm,←pow_succ]

theorem heights : ∃ d T : ℕ, 0<d ∧ ∀ n ≥ T, Target d n := by
  obtain ⟨d,T,p,g⟩ := uniform
  refine ⟨2*d,T+2^(2*d)+d^2,by omega,?_⟩
  intro n high
  obtain ⟨b,h,k,t⟩ := box p (show 2^(2*d)≤n by omega)
  have m : T ≤ n := (Nat.le_add_right T _).trans ((Nat.le_add_right ..).trans high)
  have y : d^2 ≤ n := (Nat.le_add_left ..).trans high
  have hn : 0<n := (pow_pos p 2).trans_le y
  obtain ⟨E,V,f,z,l⟩ := g n m b h k
  refine ⟨E,V,small f y,z.larger hn (by omega),?_⟩
  intro a q c x
  apply l a q c
  intro j r
  obtain ⟨_,_,_,_,_,u,v,_⟩ := c.1 j (by omega)
  have b₁ : n^2*q j ≤ a j*q j^2 := by
    rw [sq,sq,mul_assoc]
    exact Nat.mul_le_mul u.le (Nat.mul_le_mul v.le le_rfl)
  have b₂ : n^2*a j ≤ a j*q j^2 := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v.le _)
  exact ⟨t _ ((Nat.pow_le_pow_left b₁ _).trans (x j r)),t _ ((Nat.pow_le_pow_left b₂ _).trans (x j r))⟩

#print axioms box
#print axioms small
#print axioms heights
end
end SigmaStripCover
