import SigmaSupercubicAll

/-! The size estimate for six-transition families allows a coordinate cap o(m log m). -/

namespace SigmaLogFamily
noncomputable section
open Filter Finset
open scoped Classical
open SigmaFrameSample (Row Visit)
open SigmaDense
open SigmaEnvelope (Slow)
open SigmaCubicFamily (Family Bound col)
open SigmaCubicDensity (visit)
open Real (log)

variable {u : Ultrafilter ℕ} {B N q a : ℕ → ℕ} {k m j : ℕ}
variable {Q A : ℕ → ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

lemma prime_bound (p : Slow B) (k : ℕ) :
    ∀ᶠ m in atTop,k*Nat.primeCounting (B m*m)< m := by
  have g : Tendsto (fun m : ℕ => ((B m*m:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i (p.pos i)) tendsto_id
  let d : ℝ := log 4+1
  filter_upwards [g.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos),
    p.below (k*d),eventually_gt_atTop 1] with n h e b
  rw [Nat.floor_natCast] at h
  have pos : 1<(n:ℝ) := by exact_mod_cast b
  have l : log n ≤ log ((B n*n:ℕ):ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_mul_of_pos_left n (p.pos n))
  have z := (Real.log_pos pos).trans_le l
  suffices (k:ℝ)*(Nat.primeCounting (B n*n):ℝ)<(n:ℝ) by exact_mod_cast this
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))
  rw [←mul_div_assoc,div_lt_iff₀ z]
  have w := mul_lt_mul_of_pos_left (e.trans_le l) (show 0<(n:ℝ) by linarith)
  rw [Nat.cast_mul] at w ⊢
  unfold d at w
  linarith

theorem rich (d : Full u N) (p : Slow B)
    (g : ∀ᶠ i in u, (q i).Prime ∧ q i≤ B (N i)*N i) (r : Distinct u N q a) : Rich u N q a := by
  obtain ⟨A,f,e⟩ := r
  intro X hx k
  by_contra! no
  let G := {i | (q i).Prime ∧ q i≤ B (N i)*N i}
  apply d (X ∩ (A ∩ G)) (inter_mem hx (inter_mem f (Ultrafilter.mem_coe.mp g)))
  intro b
  filter_upwards [prime_bound p (b*k)] with m pm
  intro t ht
  have l : ∀ i∈t,q i∈primeList (B m*m) := by
    intro i a
    have v : (q i).Prime ∧ q i≤ B (N i)*N i := (ht i a).1.2.2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by rw [←(ht i a).2]; exact v.2)),v.1⟩
  have small (w : ℕ) : (t.filter fun i => q i=w).card≤ k := by
    by_contra! h
    have z (i) (hi : i∈t.filter fun i => q i=w) := ht i (mem_filter.mp hi).1
    refine no m w _ h (fun i hi => ⟨(z i hi).1.1,(z i hi).2⟩)
      (fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi j hj b
    exact e i (z i hi).1.2.1 j (z j hj).1.2.1 ((z i hi).2.trans (z j hj).2.symm)
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) b
  exact (Nat.mul_le_mul_left b (cap q l small)).trans_lt
    (by rw [mul_comm _ k,←mul_assoc];exact pm)

lemma both (d : Full u N) (p : Slow B)
    (g : ∀ᶠ i in u, (q i).Prime ∧ q i≤ B (N i)*N i ∧ (a i).Prime ∧ a i≤ B (N i)*N i)
    (r : Distinct u N q a) : Sample u N q a :=
  ⟨d.diffuse r, rich d p (g.mono fun _ e => ⟨e.1,e.2.1⟩) r,
    rich d p (g.mono fun _ e => e.2.2) r.swap⟩

lemma sample (d : SigmaDense.Full u level) (s : support T∈u) (p : Slow B)
    (h : ∀ m,Family (B m) m (T m) (A m) (Q m)) (z : j≤3) :
    Row u B level (col Q j) (col A j) (col Q (j+1)) (col A (j+1))
      (col Q (j+2)) (col A (j+2)) (col Q (j+3)) (col A (j+3)) := by
  have f : ∀ᶠ i in u,i∈support T := s
  have e : SigmaDense.Unique T (fun m i => Q m i j) (fun m i => A m i j) :=
    fun m => (h m).inj _ z
  have g (m i) (hi : i∈T m) := visit ((h m).chain _ hi) (C:=B m) (i:=0)
    ⟨by decide,fun d hd => by simpa using (h m).upper _ hi d hd⟩ z
  constructor
  · filter_upwards [f] with i hi
    simpa only [Nat.zero_add,level,col,pull] using g _ _ hi
  apply both d p _ (e.at s)
  filter_upwards [f] with i hi
  have y := g _ _ hi
  rw [Nat.zero_add] at y
  exact ⟨y.t.e.src.qp,y.t.hq,y.t.e.src.ap,y.t.ha⟩

lemma sparse (p : Slow B) (k : ℕ) (h : ∀ m, Family (B m) m (T m) (A m) (Q m)) :
    ∀ᶠ m in atTop,k*(T m).card< m := by
  by_contra y
  have g : ∃ᶠ m in atTop,m≤ k*(T m).card := by
    simpa only [Filter.Frequently,not_le] using y
  obtain ⟨u,s,l,d⟩ := SigmaDense.at_positions g
  exact SigmaFrameSample.impossible l p.cap
    (sample d s p h (j:=0) (by decide)) (sample d s p h (j:=1) (by decide))
    (sample d s p h (j:=2) (by decide)) (sample d s p h (j:=3) (by decide))


theorem count (p : Slow B) (k : ℕ) : ∃ M,∀ m≥ M,Bound (B m) k m := by
  have v (m : ℕ) : ∃ (S : Finset ℕ) (a q : ℕ → ℕ → ℕ),
      Family (B m) m S a q ∧ (k*S.card< m → Bound (B m) k m) := by
    by_cases e : Bound (B m) k m
    · exact ⟨∅,0,0,⟨by simp,by simp,by simp⟩,fun _ => e⟩
    unfold Bound at e
    push Not at e
    obtain ⟨S,a,q,h,n⟩ := e
    exact ⟨S,a,q,h,fun j => (j.not_ge n).elim⟩
  choose T A Q h g using v
  exact eventually_atTop.1 ((sparse p k h).mono fun m => g m)

#print axioms prime_bound
#print axioms rich
#print axioms both
#print axioms sample
#print axioms count
end
end SigmaLogFamily
