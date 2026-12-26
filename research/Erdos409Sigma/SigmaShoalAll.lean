import SigmaFrithAll

/-! For an orbit falling below a fixed power less than six infinitely often, all
three-prime samples can be taken below a fixed power less than six at a common scale. -/

namespace SigmaShoal
noncomputable section
open Finset Filter SigmaVojta.Orbit
open scoped Classical
open SigmaMarsh (Block Sample count starts room dense)

variable {x : ℕ → ℕ} {d k n M H : ℕ}

def Returns (x : ℕ → ℕ) (d : ℕ) :=
  ∀ L : ℕ,∃ n≥ L,x n^d ≤ n^(6*d-1)

lemma power (p : 0< d) (k₀ : k=64*d) (h : 1≤ H)
    (g : 2^((k+3)*(12*d-2))≤ H) (u : n < (H+1)^(k+3))
    (r : x n^d ≤ n^(6*d-1)) :
    x n^(2*d) ≤ (H^k)^(12*d-1) := by
  have t : n ≤ (2*H)^(k+3) := u.le.trans (Nat.pow_le_pow_left (by omega) _)
  have w := Nat.pow_le_pow_left r 2
  rw [←pow_mul,←pow_mul,mul_comm d,show (6*d-1)*2=12*d-2 by omega] at w
  refine (w.trans (Nat.pow_le_pow_left t _)).trans ?_
  rw [←pow_mul,mul_pow,←pow_mul]
  refine (Nat.mul_le_mul_right _ g).trans ?_
  rw [←pow_succ']
  apply Nat.pow_le_pow_right h
  rw [k₀]
  have a : 12*d-2+2=12*d := by omega
  have b : 12*d-1+1=12*d := by omega
  nlinarith only [congrArg (fun j => (64*d+3)*j) a,congrArg (fun j => (64*d)*j) b,p]

lemma weaken (p : 0< d) (h : 1≤ M) (v : n^(2*d)≤ M^(12*d-1)) : n ≤ M^7 := by
  apply le_of_pow_le_pow_left₀ (show 2*d ≠ 0 by omega) (Nat.zero_le _)
  rw [←pow_mul]
  exact v.trans (Nat.pow_le_pow_right h (by omega))

/-- Keep the endpoint of the chosen quiet interval inside the original return. -/
lemma block (s : Chain x) (m : 0< M) (h : 0< H)
    (r : H*(2*(2*H)*(M+H))≤ n) (d : x n≤ M^7) (f : M^7<2^H) :
    ∃ c,Block x M H c ∧ c+M+H≤ n := by
  let L := 2*(2*H)*(M+H)
  have t : 0+H*L≤ n := by simpa [L] using r
  obtain ⟨j,g,y⟩ := SigmaHeavy.double s (((s.inc.monotone t).trans d).trans_lt f)
  have v : 0+j*L+L≤ n := by
    rw [add_assoc,←Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ g) _).trans t
  rw [Nat.succ_mul,←add_assoc] at y
  obtain ⟨i,u,a⟩ := (show ∃ i∈range (2*(2*H)), SigmaHeavy.Quiet (2*H) x (0+j*L) (M+H) i from by
    obtain ⟨i,r⟩ := card_pos.mp ((Nat.zero_le _).trans_lt
      (SigmaHeavy.blocks (M:=2*H) (L:=M+H) s (by omega) y))
    exact ⟨i,mem_filter.mp r⟩)
  have w := mem_range.mp u
  let c := 0+j*L+i*(M+H)
  have e : c+M+H ≤ n := by
    unfold c
    rw [add_assoc _ M,add_assoc,←Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ w) _).trans v
  refine ⟨c,⟨count s m ?_,(s.inc.monotone e).trans d⟩,e⟩
  rw [add_assoc c]
  exact a

lemma level (s : Chain x) (p : 0< d) (r : Returns x d) (L : ℕ) :
    ∃ H c,L< H ∧ Block x (H^(64*d)) H c ∧
      x (c+H^(64*d)+H)^(2*d) ≤ (H^(64*d))^(12*d-1) := by
  let k := 64*d
  have g : 0< k := by unfold k;omega
  obtain ⟨J,t⟩ := eventually_atTop.1 (SigmaHeavy.exponential (k*7))
  let W := max (max (L+1) 8) (max J (2^((k+3)*(12*d-2))))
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
      ∀ i,x (C i+M i+H i)^(2*d) ≤ M i^(12*d-1) := by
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
    (c : ∀ i,x (K i+V i+L i)^(2*d) ≤ V i^(12*d-1)) (r : Dash u V m)
    (l : Tendsto g v u) (e : V ∘ g=W) :
    ∀ᶠ i in v,x (((fun j => p j+m j) ∘ g) i)^(2*d) ≤ W i^(12*d-1) := by
  subst W
  have t : ∀ᶠ i in u,x (p i+m i)^(2*d) ≤ V i^(12*d-1) := by
    filter_upwards [s.band,shorter s.long (s.shrink r)] with i h y
    exact (Nat.pow_le_pow_left (s.chain.inc.monotone (by omega : p i+m i≤ K i+V i+L i)) _).trans
      (c i)
  exact l.eventually t

open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaFrith (Rare Drift Correction)
open SigmaFerry (Fresh)
open SigmaOrchid (End)
open SigmaCondor (orbit Unitary)

/-- The same power saving holds uniformly in the requested precision. -/
def TightObstruction (x : ℕ → ℕ) (d : ℕ) :=
  ∃ (u : Ultrafilter ℕ) (V : ℕ → ℕ) (l : Tendsto V u atTop) (C : ℝ),1≤ C ∧
    ∀ ε : ℝ,0<ε → ε<1 → ∃ (P a q R F b : ℕ → ℕ) (J : IntermediateField ℚ (U u))
      (D : Derivation ℚ (U u) (U u)),Rare u x V P a q R F b ∧ Fresh J a q R ∧
      End l ε J ∧ Drift l ε J a q R F D ∧ Correction V C ε J q R ∧
      (∀ᶠ i in u,x (P i)^(2*d) ≤ V i^(12*d-1))

theorem necessary (s : Chain x) (p : 0< d) (r : Returns x d) : TightObstruction x d := by
  obtain ⟨u,V,H,K,p,s,z⟩ := sample s p r
  obtain ⟨f,y,D,v,t,b⟩ := SigmaSounding.bundle s
  have l := s.top.comp b.samples.head
  obtain ⟨C,j⟩ := SigmaLagoon.universal 8 l
  refine ⟨v,_,l,C,(by norm_num : (1:ℝ)≤((8:ℕ):ℝ)+1).trans j.1,?_⟩
  intro ε r e
  obtain ⟨o,i,E,a,q,R,F,b₀,h,y,k⟩ := SigmaFrith.scarce s b r e.le
  obtain ⟨⟨D,m⟩,c⟩ := y.drift h k j r e
  exact ⟨_,a,q,R,F,b₀,E,D,y,k,h,m,c,shift s z (m:=(f i).val) (f i).property
    (b.samples.projects o) (funext (b.samples.scale o))⟩

theorem sixth {n : ℕ} (h : 1< n) (w : Unitary n) :
    (∃ i : ℕ,Squarefree (orbit n i)) ∨
    (∀ d : ℕ,0< d → ∃ T : ℕ,∀ j≥ T,j^(6*d-1)< orbit n j^d) ∨
    ∃ d : ℕ,0< d ∧ TightObstruction (orbit n) d := by
  apply or_iff_not_imp_left.mpr
  intro m
  push Not at m
  apply or_iff_not_imp_left.mpr
  intro r
  push Not at r
  obtain ⟨d,p,t⟩ := r
  exact ⟨d,p,necessary (SigmaCondor.chain h w m) p t⟩

#print axioms power
#print axioms weaken
#print axioms block
#print axioms level
#print axioms sample
#print axioms shift
#print axioms necessary
#print axioms sixth

end
end SigmaShoal
