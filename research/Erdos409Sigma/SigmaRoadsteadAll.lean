import SigmaCliffAll

/-! Preserve a strict seventh-power saving through sampling, projection
and the selection of simultaneous motions. -/

namespace SigmaRoadstead
noncomputable section
open Finset Filter SigmaVojta.Orbit
open scoped Classical
open SigmaMarsh (Returns Block Sample starts room dense)
open SigmaShoal (block)

variable {x : ℕ → ℕ} {d : ℕ}

section
variable {k n M H : ℕ}

lemma power (p : 0< d) (k₀ : k=64*d) (h : 1≤ H)
    (g : 2^((k+3)*(14*d-2))≤ H) (u : n < (H+1)^(k+3))
    (r : x n^d ≤ n^(7*d-1)) :
    x n^(2*d) ≤ (H^k)^(14*d-1) := by
  have t : n ≤ (2*H)^(k+3) := u.le.trans (Nat.pow_le_pow_left (by omega) _)
  have w := Nat.pow_le_pow_left r 2
  rw [←pow_mul,←pow_mul,mul_comm d,show (7*d-1)*2=14*d-2 by omega] at w
  refine (w.trans (Nat.pow_le_pow_left t _)).trans ?_
  rw [←pow_mul,mul_pow,←pow_mul]
  refine (Nat.mul_le_mul_right _ g).trans ?_
  rw [←pow_succ']
  apply Nat.pow_le_pow_right h
  rw [k₀]
  have a : 14*d-2+2=14*d := by omega
  have b : 14*d-1+1=14*d := by omega
  nlinarith only [congrArg (fun j => (64*d+3)*j) a,congrArg (fun j => (64*d)*j) b,p]

lemma weaken (p : 0< d) (h : 1≤ M) (v : n^(2*d)≤ M^(14*d-1)) : n ≤ M^7 := by
  apply le_of_pow_le_pow_left₀ (show 2*d ≠ 0 by omega) (Nat.zero_le _)
  rw [←pow_mul]
  exact v.trans (Nat.pow_le_pow_right h (by omega))

lemma level (s : Chain x) (p : 0< d) (r : Returns x d) (L : ℕ) :
    ∃ H c,L< H ∧ Block x (H^(64*d)) H c ∧
      x (c+H^(64*d)+H)^(2*d) ≤ (H^(64*d))^(14*d-1) := by
  let k := 64*d
  have g : 0< k := by unfold k;omega
  obtain ⟨J,t⟩ := eventually_atTop.1 (SigmaHeavy.exponential (k*7))
  let W := max (max (L+1) 8) (max J (2^((k+3)*(14*d-2))))
  obtain ⟨n,w,v⟩ := r (W^(k+3))
  let H := Nat.nthRoot (k+3) n
  have f : W≤ H := (Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr w
  have u : n < (H+1)^(k+3) :=
    lt_of_not_ge fun e => Nat.not_succ_le_self H ((Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr e)
  have y : H^(k+3)≤ n := Nat.pow_nthRoot_le (.inl (by omega : k+3≠0))
  unfold W at f
  have h : 8≤ H := by omega
  have m : 0< H^k := pow_pos (by omega : 0< H) k
  have z := power p (show k=64*d from rfl) (by omega) (by omega) u v
  obtain ⟨c,a,e⟩ := block s m (by omega) ((room h g).trans y)
    (weaken p m z) (by rw [←pow_mul];exact t H (by omega))
  exact ⟨H,c,by omega,a,(Nat.pow_le_pow_left (s.inc.monotone e) _).trans z⟩

open SigmaGaps (first pos shorter)
open SigmaRange (Dash)

theorem sample (s : Chain x) (t : 0< d) (r : Returns x d) :
    ∃ (u : Ultrafilter ℕ) (M H C p : ℕ → ℕ), Sample u x M H C p ∧
      ∀ i,x (C i+M i+H i)^(2*d) ≤ M i^(14*d-1) := by
  choose G B h j k using level s t r
  let f : ℕ → ℕ := Nat.rec 0 (fun _ y => G y)
  let H := G ∘ f
  let C := B ∘ f
  let M := fun i => H i^(64*d)
  have g : StrictMono H := strictMono_nat_of_lt_succ fun i => h (f (i+1))
  have b : ∀ i,Block x (M i) (H i) (C i) := fun _ => j _
  have z : StrictMono M := fun _ _ h => Nat.pow_lt_pow_left (g h) (by omega)
  obtain ⟨u,w,v,l⟩ := SigmaDense.sample (dense z b)
  have a : Tendsto first u atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [v.eventually (eventually_ge_atTop (M j))] with i e
    exact z.le_iff_le.mp e
  have y : ∀ᶠ i in u,pos i∈starts x (C (first i)) (M (first i)) (H (first i)) :=
    Ultrafilter.mem_coe.mpr w
  refine ⟨u,M ∘ first,H ∘ first,C ∘ first,fun i => C (first i)+pos i,
    ⟨s,v,l,g.tendsto_atTop.comp a,⟨64*d,by omega,fun _ => rfl⟩,
      fun _ _ e => congrArg C (z.injective e),?_,?_,?_⟩,fun _ => k _⟩
  · intro i j e h
    have w : first i=first j := z.injective e
    rw [w] at h
    calc i = Nat.pair (first i) (pos i) := (Nat.pair_unpair i).symm
         _ = Nat.pair (first j) (pos j) := by rw [w,Nat.add_left_cancel h]
         _ = j := Nat.pair_unpair j
  · filter_upwards [y] with i e
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (mem_range.mp (mem_filter.mp e).1) _⟩
  filter_upwards [y] with i e j h
  exact Block.run s (b _) e h

variable {u v : Ultrafilter ℕ} {V W K L p m g : ℕ → ℕ}

lemma shift (s : Sample u x V L K p)
    (c : ∀ i,x (K i+V i+L i)^(2*d) ≤ V i^(14*d-1)) (r : Dash u V m)
    (l : Tendsto g v u) (e : V ∘ g=W) :
    ∀ᶠ i in v,x (((fun j => p j+m j) ∘ g) i)^(2*d) ≤ W i^(14*d-1) := by
  subst W
  have t : ∀ᶠ i in u,x (p i+m i)^(2*d) ≤ V i^(14*d-1) := by
    filter_upwards [s.band,shorter s.long (s.shrink r)] with i h y
    exact (Nat.pow_le_pow_left (s.chain.inc.monotone (by omega : p i+m i≤ K i+V i+L i)) _).trans
      (c i)
  exact l.eventually t

end

open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open scoped Topology

variable {u v : Ultrafilter ℕ} {M A : ℕ → ℕ}

lemma strict (l : Tendsto M u atTop) (h : N u A∈small (rate_top l))
    (p : 0< d) (lo : ∀ᶠ i in u,0< A i)
    (cap : ∀ᶠ i in u,A i^(2*d) ≤ M i^(14*d-1)) :
    SigmaChestnut.level M (N u A) < 7 := by
  have n : N u A≠0 := mk_ne_zero.mpr (lo.mono fun _ p => Nat.cast_ne_zero.mpr p.ne')
  have v : 0<((2*d:ℕ):ℝ) := by positivity
  have k : SigmaChestnut.level M (N u A) ≤ ((14*d-1:ℕ):ℝ)/((2*d:ℕ):ℝ) := by
    apply le_of_tendsto (SigmaChestnut.limit (l:=l) h n)
    filter_upwards [(rate_top l).eventually (eventually_gt_atTop 0),lo,cap,
      eventually_rep_mk u (fun i => (A i:ℚ))] with i g e b z
    have w := Real.log_le_log (show 0<((A i^(2*d):ℕ):ℝ) by positivity)
      (show ((A i^(2*d):ℕ):ℝ) ≤ ((M i^(14*d-1):ℕ):ℝ) by exact_mod_cast b)
    rw [SigmaChestnut.index,show (N u A).rep i=(A i:ℚ) from z,Rat.cast_natCast,
      div_le_div_iff₀ g v,mul_comm]
    simpa only [Nat.cast_pow,Real.log_pow,rate] using w
  apply k.trans_lt
  rw [div_lt_iff₀ v,Nat.cast_sub (by omega : 1≤14*d)]
  push_cast
  linarith

lemma small_of_cap (l : Tendsto M u atTop) (p : 0< d)
    (cap : ∀ᶠ i in u,A i^(2*d) ≤ M i^(14*d-1)) :
    N u A∈small (rate_top l) := by
  apply SigmaDouble.nat_small (k:=7) l
  filter_upwards [l.eventually (eventually_ge_atTop 1),cap] with i v h
  exact weaken p v h

lemma log_cap (l : Tendsto M u atTop) (p : 0< d) (lo : ∀ᶠ i in u,0< A i)
    (cap : ∀ᶠ i in u,A i^(2*d) ≤ M i^(14*d-1)) :
    SigmaChestnut.level M (N u A) < 7 :=
  strict l (small_of_cap l p cap) p lo cap

open SigmaSounding (Bundle)
open SigmaLagoon (Universal)
open SigmaTri (first index)
open SigmaQuint (Offset)
open SigmaFrith (Rare)
open SigmaCoast (Cross Moving moving flip back)

open SigmaRange (Dash)
variable {V H K p : ℕ → ℕ}
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
variable {t : ℕ → SigmaTri.Sample} {C ε : ℝ}

lemma shift_strict {m g W : ℕ → ℕ} (s : Sample u x V H K p) (t : 0< d)
    (c : ∀ i,x (K i+V i+H i)^(2*d) ≤ V i^(14*d-1)) (r : Dash u V m)
    (l : Tendsto g v u) (e : V ∘ g=W) :
    SigmaChestnut.level W (N v (fun i => x (p (g i)+m (g i)))) < 7 := by
  subst W
  exact log_cap (s.top.comp l) t (.of_forall fun _ => Nat.zero_lt_one.trans (s.chain.gt _))
    (shift s c r l rfl)

lemma select (s : Sample u x V H K p) (w : Bundle s.top x p f y D v t)
    (d₀ : ∀ i,x (K i+V i+H i)^(2*d)≤ V i^(14*d-1))
    (j : Universal 8 v (V ∘ first t) C) (p₁ : 0<ε) (p₂ : ε<1) :
    let W := V ∘ first t
    let l := s.top.comp w.samples.head
    ∃ g m a q R F b : ℕ → ℕ,Cross u v V W g m ∧
      Rare v x W (fun i => p (g i)+m i) a q R F b ∧
      (∀ᶠ i in v,x (p (g i)+m i)^(2*d)≤ W i^(14*d-1)) ∧
      Moving l ε a q R F ∧ Moving l ε a R q F := by
  obtain ⟨o,i,E,a,q,R,F,b,h,z,k⟩ := SigmaFrith.scarce s w p₁ p₂.le
  have d₁ := w.samples.projects o
  have e : V ∘ index t o=V ∘ first t := funext (w.samples.scale o)
  have r : Dash v (V ∘ first t) ((f i).val ∘ index t o) := by
    rw [←e]
    exact fun n => d₁.eventually ((f i).property n)
  exact ⟨_,_,a,q,R,F,b,⟨d₁,e,r⟩,z,shift s d₀ (m:=(f i).val) (f i).property d₁ e,
    moving z h k j p₁ p₂,moving (flip z) h (back k) j p₁ p₂⟩

#print axioms power
#print axioms weaken
#print axioms level
#print axioms sample
#print axioms shift
#print axioms strict
#print axioms small_of_cap
#print axioms log_cap
#print axioms shift_strict
#print axioms select

end
end SigmaRoadstead
