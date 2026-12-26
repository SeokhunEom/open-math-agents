import SigmaSailShift

/-! Dense blocks of rough inputs under any fixed power deficit below seven, with a recurrence for subpower labels. -/

/- In a short interval of controlled growth, most starting points have a rough forward window. -/

namespace SigmaMarsh
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaHeavy (Balanced Simple Rough)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}

def cost (x : ℕ → ℕ) (c H i : ℕ) := x (c+i+H)-x (c+i)

lemma total (s : Chain x) (c M H : ℕ) :
    ∑ i ∈ range M,cost x c H i ≤ H*(x (c+M+H)-x c) := by
  let f := fun i => x (c+i)
  have z : (∑ i ∈ range M,cost x c H i) + ∑ i ∈ range M,f i =
      ∑ i ∈ range M,f (H+i) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    dsimp [cost,f]
    rw [Nat.sub_add_cancel (s.inc.monotone (Nat.le_add_right ..)),add_comm H i,add_assoc]
  have l : H*x c ≤ ∑ i ∈ range H,f i := by
    simpa only [sum_const,card_range,smul_eq_mul] using
      (sum_le_sum (s:=range H) (fun (i : ℕ) _ => s.inc.monotone (Nat.le_add_right c i)))
  have u : ∑ i ∈ range H,f (M+i) ≤ H*x (c+M+H) := by
    rw [show H*x (c+M+H) = ∑ _i ∈ range H,x (c+M+H) by simp]
    apply sum_le_sum
    intro i h
    exact s.inc.monotone (by have := mem_range.mp h;omega)
  have r := sum_range_add f H M
  rw [add_comm H M,sum_range_add f M H] at r
  rw [Nat.mul_sub]
  omega

def good (x : ℕ → ℕ) (c M H i : ℕ) := M*cost x c H i < x c

def starts (x : ℕ → ℕ) (c M H : ℕ) :=
  (range M).filter (good x c M H)

lemma count (s : Chain x) (m : 0<M)
    (v : 2*H*(x (c+M+H)-x c)<x c) :
    M < 2*(starts x c M H).card := by
  let S := (range M).filter fun i => ¬good x c M H i
  have z : S.card*x c ≤ M*(H*(x (c+M+H)-x c)) := by
    calc
      _ = ∑ _i ∈ S,x c := by simp
      _ ≤ ∑ i ∈ S,M*cost x c H i := by
        exact sum_le_sum (fun i h => le_of_not_gt (mem_filter.mp h).2)
      _ ≤ _ := by
        rw [←mul_sum]
        exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (filter_subset _ _)).trans (total s c M H))
  have w : 2*S.card < M := by
    refine Nat.lt_of_mul_lt_mul_right (show 2*S.card*x c < M*x c from ?_)
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left 2 z).trans_lt
    rw [show 2*(M*(H*(x (c+M+H)-x c)))=M*(2*H*(x (c+M+H)-x c)) by ring]
    exact Nat.mul_lt_mul_of_pos_left v m
  have h : (starts x c M H).card+S.card=(range M).card := card_filter_add_card_filter_not _
  rw [card_range] at h
  omega

#print axioms total
#print axioms count

end
end SigmaMarsh

/- An end bound by a fixed power yields an interval with many starts in a single translate of the scale. -/

namespace SigmaMarsh
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaHeavy (Balanced Simple Rough)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}

structure Block (x : ℕ → ℕ) (M H c : ℕ) : Prop where
  count : M < 2*(starts x c M H).card
  cap : x (c+M+H)≤ M^7

lemma Block.run (s : Chain x) (v : Block x M H c) (t : i∈starts x c M H) (h : j< H) :
    Rough M (x (c+i+j)) ∧ x (c+i+j)≤ M^7 := by
  obtain ⟨u,g⟩ := mem_filter.mp t
  have e := mem_range.mp u
  exact ⟨SigmaHeavy.rough s h (g.trans_le (s.inc.monotone (Nat.le_add_right ..))),
    (s.inc.monotone (by omega)).trans v.cap⟩

lemma block (s : Chain x) (m : 0< M) (h : 0< H)
    (r : H*(2*(2*H)*(M+H))≤ n) (d : x n≤ M^7) (f : M^7<2^H) :
    ∃ c,Block x M H c := by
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
  refine ⟨c,count s m ?_,(s.inc.monotone e).trans d⟩
  rw [add_assoc c]
  exact a

#print axioms Block.run
#print axioms block

end
end SigmaMarsh

/- A fixed deficit below the seventh power leaves room for a positive power of consecutive steps. -/

namespace SigmaMarsh
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaHeavy (Balanced Simple Rough)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}

def Returns (x : ℕ → ℕ) (d : ℕ) :=
  ∀ L : ℕ,∃ n≥ L,x n^d ≤ n^(7*d-1)

lemma room (h : 8≤ H) (g : 0< k) :
    H*(2*(2*H)*(H^k+H)) ≤ H^(k+3) := by
  calc
    _ ≤ H*(2*(2*H)*(H^k+H^k)) := by
      gcongr
      exact Nat.le_self_pow g.ne' _
    _ = 8*(H^k*H^2) := by ring
    _ ≤ H*(H^k*H^2) := Nat.mul_le_mul_right _ h
    _ = _ := by rw [pow_add];ring

lemma power (p : 0< d) (k₀ : k=32*d) (h : 1≤ H) (g : 2^((k+3)*(7*d-1))≤ H)
    (u : n < (H+1)^(k+3)) (r : x n^d ≤ n^(7*d-1)) : x n≤(H^k)^7 := by
  have t : n ≤ (2*H)^(k+3) := u.le.trans (Nat.pow_le_pow_left (by omega) _)
  apply le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _)
  refine (r.trans (Nat.pow_le_pow_left t _)).trans ?_
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul]
  refine (Nat.mul_le_mul_right _ g).trans ?_
  rw [←pow_succ']
  apply Nat.pow_le_pow_right h
  rw [Nat.mul_sub,Nat.mul_one,k₀]
  have : 32*d+3 ≤ (32*d+3)*(7*d) := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul] at this ⊢
  nlinarith [Nat.sub_add_cancel this]

lemma level (s : Chain x) (p : 0< d) (r : Returns x d) (L : ℕ) :
    ∃ H c,L< H ∧ Block x (H^(32*d)) H c := by
  let k := 32*d
  have g : 0< k := by unfold k;omega
  obtain ⟨J,t⟩ := eventually_atTop.1 (SigmaHeavy.exponential (k*7))
  let W := max (max (L+1) 8) (max J (2^((k+3)*(7*d-1))))
  obtain ⟨n,w,v⟩ := r (W^(k+3))
  let H := Nat.nthRoot (k+3) n
  have f : W≤ H := (Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr w
  have u : n < (H+1)^(k+3) :=
    lt_of_not_ge fun e => Nat.not_succ_le_self H ((Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr e)
  have y : H^(k+3)≤ n := Nat.pow_nthRoot_le (.inl (by omega : k+3≠0))
  unfold W at f
  have h : 8≤ H := by omega
  obtain ⟨c,a⟩ := block s (pow_pos (by omega : 0< H) k) (by omega)
    ((room h g).trans y) (power p rfl (by omega) (by omega) u v) (by rw [←pow_mul];exact t H (by omega))
  exact ⟨H,c,by omega,a⟩

#print axioms room
#print axioms power
#print axioms level

end
end SigmaMarsh

/- Choose a full collection of translates whose starts occupy a single interval per scale. -/

namespace SigmaMarsh
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
variable {u : Ultrafilter ℕ} {M H C x p m : ℕ → ℕ} {d k : ℕ}

lemma choose (s : Chain x) (p : 0< d) (r : Returns x d) :
    ∃ H C : ℕ → ℕ,StrictMono H ∧ ∀ i,Block x (H i^(32*d)) (H i) (C i) := by
  choose H C h g using level s p r
  let t : ℕ → ℕ := Nat.rec 0 (fun _ y => H y)
  exact ⟨H ∘ t,C ∘ t,strictMono_nat_of_lt_succ fun i => h (t (i+1)),fun _ => g _⟩

def selections (x M H C : ℕ → ℕ) : Set ℕ :=
  {i | pos i∈starts x (C (first i)) (M (first i)) (H (first i))}

lemma dense (d : StrictMono M) (g : ∀ i,Block x (M i) (H i) (C i)) :
    ¬Thin (M ∘ first) (selections x M H C) := by
  intro e
  obtain ⟨n,h⟩ := (d.tendsto_atTop.eventually (e 2)).exists
  let A := starts x (C n) (M n) (H n)
  have v : Function.Injective (Nat.pair n) := by
    intro i j t
    simpa only [pos,Nat.unpair_pair] using congrArg pos t
  have w := h (A.image (Nat.pair n)) (by
    intro j b
    obtain ⟨i,k,rfl⟩ := mem_image.mp b
    simpa only [selections,first,pos,Set.mem_ofPred_eq,Nat.unpair_pair,Function.comp_apply,and_true]
      using k)
  rw [card_image_of_injective _ v] at w
  exact (g n).count.not_ge w.le

structure Sample (u : Ultrafilter ℕ) (x M H C p : ℕ → ℕ) : Prop where
  chain : Chain x
  top : Tendsto M u atTop
  full : Full u M
  long : Tendsto H u atTop
  scale : ∃ k : ℕ,0< k ∧ ∀ i,M i=H i^k
  same : ∀ i j,M i=M j → C i=C j
  inject : ∀ i j,M i=M j → p i=p j → i=j
  band : ∀ᶠ i in u,C i≤ p i ∧ p i< C i+M i
  run : ∀ᶠ i in u,∀ j< H i,SigmaHeavy.Rough (M i) (x (p i+j)) ∧ x (p i+j)≤ M i^7

theorem sample (s : Chain x) (t : 0< d) (r : Returns x d) :
    ∃ (u : Ultrafilter ℕ) (M H C p : ℕ → ℕ),Sample u x M H C p := by
  obtain ⟨H,C,g,b⟩ := choose s t r
  let M := fun i => H i^(32*d)
  have z : StrictMono M := fun _ _ h => Nat.pow_lt_pow_left (g h) (by omega)
  obtain ⟨u,w,v,f⟩ := SigmaDense.sample (dense z b)
  have a : Tendsto first u atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [v.eventually (eventually_ge_atTop (M j))] with i e
    exact z.le_iff_le.mp e
  have y : ∀ᶠ i in u,pos i∈starts x (C (first i)) (M (first i)) (H (first i)) :=
    Ultrafilter.mem_coe.mpr w
  refine ⟨u,M ∘ first,H ∘ first,C ∘ first,fun i => C (first i)+pos i,s,v,f,
    g.tendsto_atTop.comp a,⟨32*d,by omega,fun _ => rfl⟩,
    fun _ _ e => congrArg C (z.injective e),?_,?_,?_⟩
  · intro i j e h
    have k : first i=first j := z.injective e
    rw [k] at h
    calc i = Nat.pair (first i) (pos i) := (Nat.pair_unpair i).symm
         _ = Nat.pair (first j) (pos j) := by rw [k,Nat.add_left_cancel h]
         _ = j := Nat.pair_unpair j
  · filter_upwards [y] with i e
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (mem_range.mp (mem_filter.mp e).1) _⟩
  filter_upwards [y] with i e j h
  exact Block.run s (b _) e h

#print axioms choose
#print axioms dense
#print axioms sample

end
end SigmaMarsh

/- Every subpower shift stays in the rough interval. Each subpower list label also returns at a positive subpower shift. -/

namespace SigmaMarsh
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
variable {u : Ultrafilter ℕ} {M H C x p m : ℕ → ℕ} {d k : ℕ}

open SigmaGaps (lag Later Apart spread intervals shorter occurs)
variable {I : Type} {c : ℕ → I} {P : ℕ → Prop}

lemma Sample.shrink (s : Sample u x M H C p) (v : Dash u M m) : Dash u H m := by
  obtain ⟨k,g,e⟩ := s.scale
  intro d
  filter_upwards [v (d*k)] with i t
  rw [pow_mul,e] at t
  exact (Nat.pow_le_pow_iff_left g.ne').mp t

lemma Sample.walk (s : Sample u x M H C p) (v : Dash u M m) :
    ∀ᶠ i in u,SigmaHeavy.Rough (M i) (x (p i+m i)) ∧ x (p i+m i)≤ M i^7 := by
  filter_upwards [s.run,shorter s.long (s.shrink v)] with i j k
  exact j (m i) k

theorem Sample.returns (s : Sample u x M H C p) (v : Small u M plain c) (t : ∀ᶠ i in u,P i) :
    ∃ h f : ℕ → ℕ,Dash u M h ∧
      ∀ᶠ i in u,0< h i ∧ P (f i) ∧ M (f i)=M i ∧ c (f i)=c i ∧ p (f i)=p i+h i := by
  let Q i := P i ∧ C i ≤ p i
  let b := lag M p Q c
  have q : Apart M c Q (fun i => p i-C i) b := by
    intro i j a r l e z
    have y := s.same i j l
    have d : p i+b i≤ p j ∨ p j+b j≤ p i := intervals s.inject i j a r l e z
    have w := a.2
    have h := r.2
    dsimp only
    omega
  have g : Dash u M b := by
    apply spread (C:=1) s.top s.full v q
    filter_upwards [t,s.band] with i a h
    exact ⟨⟨a,h.1⟩,by omega⟩
  have j : ∀ᶠ i in u,Later M p Q c i (b i) := (shorter s.top g).mono fun _ => occurs
  choose! f a y z r using fun i (t : Later M p Q c i (b i)) => t.2
  exact ⟨b,f,g,j.mono fun i e => ⟨e.1,(a i e).1,y i e,z i e,r i e⟩⟩

#print axioms Sample.shrink
#print axioms Sample.walk
#print axioms Sample.returns

end
end SigmaMarsh
