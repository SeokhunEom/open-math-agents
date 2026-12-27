import SigmaHarbourBundle

/-! Fixing the target accuracy first keeps the quiet interval at a
positive power of the sampling level, so every subpower shift is covered. -/

namespace SigmaHarbour
noncomputable section
open Finset Filter SigmaVojta.Orbit
open scoped Classical
open SigmaMarsh (count starts room selections)
open SigmaGaps (first pos shorter)
open SigmaRange (Dash)
variable {x : ℕ → ℕ} {d : ℕ}

def Returns (x : ℕ → ℕ) :=
  ∀ d : ℕ,0< d → ∀ L : ℕ,∃ n≥ L,x n^d≤ n^(7*d+1)

section
variable {k n M H : ℕ}

lemma power (p : 0< d) (k₀ : k=64*d) (h : 1≤ H)
    (g : 2^((k+3)*(14*d+1))≤ H) (u : n < (H+1)^(k+3))
    (r : x n^(2*d) ≤ n^(7*(2*d)+1)) :
    x n^d ≤ (H^k)^(7*d+1) := by
  have t : n ≤ (2*H)^(k+3) := u.le.trans (Nat.pow_le_pow_left (by omega) _)
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (Nat.zero_le _)
  rw [←pow_mul,mul_comm d,←pow_mul,←pow_mul]
  rw [show 7*(2*d)+1=14*d+1 by omega] at r
  refine (r.trans (Nat.pow_le_pow_left t _)).trans ?_
  rw [←pow_mul,mul_pow]
  refine (Nat.mul_le_mul_right _ g).trans ?_
  rw [←pow_succ']
  apply Nat.pow_le_pow_right h
  rw [k₀]
  nlinarith only [p]

lemma weaken (p : 0< d) (h : 1≤ M) (v : n^d≤ M^(7*d+1)) : n ≤ M^9 := by
  apply le_of_pow_le_pow_left₀ p.ne' (Nat.zero_le _)
  rw [←pow_mul]
  exact v.trans (Nat.pow_le_pow_right h (by omega))

lemma block (s : Chain x) (m : 0< M) (h : 0< H)
    (r : H*(2*(2*H)*(M+H))≤ n) (f : x n<2^H) :
    ∃ c,M < 2*(starts x c M H).card ∧ c+M+H≤ n := by
  let L := 2*(2*H)*(M+H)
  have t : 0+H*L≤ n := by simpa [L] using r
  obtain ⟨j,g,y⟩ := SigmaHeavy.double s ((s.inc.monotone t).trans_lt f)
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
  refine ⟨c,count s m ?_,e⟩
  rw [add_assoc c]
  exact a

lemma level (s : Chain x) (p : 0< d)
    (r : ∀ L : ℕ,∃ n≥ L,x n^(2*d) ≤ n^(7*(2*d)+1)) (L : ℕ) :
    ∃ H c,L< H ∧ H^(64*d) < 2*(starts x c (H^(64*d)) H).card ∧
      x (c+H^(64*d)+H)^d ≤ (H^(64*d))^(7*d+1) := by
  let k := 64*d
  have g : 0< k := by unfold k;omega
  obtain ⟨J,t⟩ := eventually_atTop.1 (SigmaHeavy.exponential (k*9))
  let W := max (max (L+1) 8) (max J (2^((k+3)*(14*d+1))))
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
    ((weaken p m z).trans_lt (by rw [←pow_mul];exact t H (by omega)))
  exact ⟨H,c,by omega,a,(Nat.pow_le_pow_left (s.inc.monotone e) _).trans z⟩

end

open SigmaDense (Thin)
variable {M H C : ℕ → ℕ}

lemma dense (d : StrictMono M) (g : ∀ i,M i<2*(starts x (C i) (M i) (H i)).card) :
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
  exact (g n).not_ge w.le


theorem sample_of (s : Chain x) (t : 0< d) (r : ∀ L : ℕ,∃ n≥ L,x n^(2*d) ≤ n^(7*(2*d)+1)) :
    ∃ (u : Ultrafilter ℕ) (M H C p : ℕ → ℕ), Sample u x M H C p ∧
      ∀ i,x (C i+M i+H i)^d ≤ M i^(7*d+1) := by
  choose G B h j k using level s t r
  let f : ℕ → ℕ := Nat.rec 0 (fun _ y => G y)
  let H := G ∘ f
  let C := B ∘ f
  let M := fun i => H i^(64*d)
  have g : StrictMono H := strictMono_nat_of_lt_succ fun i => h (f (i+1))
  have b : ∀ i,M i<2*(starts x (C i) (M i) (H i)).card := fun _ => j _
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
  filter_upwards [y,v.eventually (eventually_ge_atTop 1)] with i e a j h
  have d₀ : pos i < M (first i) := mem_range.mp (mem_filter.mp e).1
  have q : x (C (first i)+M (first i)+H (first i)) ≤ M (first i)^9 :=
    weaken t a (k (f (first i)))
  change j < H (first i) at h
  change SigmaHeavy.Rough (M (first i)) (x (C (first i)+pos i+j)) ∧
        x (C (first i)+pos i+j)≤ M (first i)^9
  exact ⟨SigmaHeavy.rough s h ((mem_filter.mp e).2.trans_le (s.inc.monotone (Nat.le_add_right ..))),
    (s.inc.monotone (by omega)).trans q⟩

theorem sample (s : Chain x) (t : 0< d) (r : Returns x) :
    ∃ (u : Ultrafilter ℕ) (M H C p : ℕ → ℕ), Sample u x M H C p ∧
      ∀ i,x (C i+M i+H i)^d ≤ M i^(7*d+1) :=
  sample_of s t (r _ (by omega))

variable {u v : Ultrafilter ℕ} {V W K L p m g : ℕ → ℕ}

lemma endpoint (s : Sample u x V L K p) (t : 0< d)
    (c : ∀ i,x (K i+V i+L i)^d ≤ V i^(7*d+1)) :
    ∀ᶠ i in u,x (K i+V i+L i)≤ V i^9 :=
  (s.top.eventually (eventually_ge_atTop 1)).mono fun i h => weaken t h (c i)

lemma shift (s : Sample u x V L K p)
    (c : ∀ i,x (K i+V i+L i)^d ≤ V i^(7*d+1)) (r : Dash u V m)
    (l : Tendsto g v u) (e : V ∘ g=W) :
    ∀ᶠ i in v,x (((fun j => p j+m j) ∘ g) i)^d ≤ W i^(7*d+1) := by
  subst W
  have t : ∀ᶠ i in u,x (p i+m i)^d ≤ V i^(7*d+1) := by
    filter_upwards [s.band,shorter s.long (s.shrink r)] with i h y
    exact (Nat.pow_le_pow_left (s.chain.inc.monotone (by omega : p i+m i≤ K i+V i+L i)) _).trans
      (c i)
  exact l.eventually t

#print axioms power
#print axioms weaken
#print axioms block
#print axioms level
#print axioms dense
#print axioms sample_of
#print axioms sample
#print axioms endpoint
#print axioms shift

end
end SigmaHarbour
