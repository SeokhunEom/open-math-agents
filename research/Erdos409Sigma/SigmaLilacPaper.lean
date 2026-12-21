import SigmaOrchidPaper
import SigmaSailSample
import SigmaPoplarPaper
import SigmaSailShift

/-! Two radii of shapes give marked transitions at separated shifts. -/

/-! Retain two radii of adjacent shapes around the chosen starting triple. -/

namespace SigmaLilac
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}
open SigmaSail (Shape Run Possible Row Returns sizes bracket adjacent)
open SigmaPoplar (Split)

structure Block (M B H : ℕ) (x : ℕ → ℕ) (b : ℕ) : Prop where
  triple : Distinct M B (x b)
  big : 256≤ M
  band : B^degree≤ M^(degree+1)
  source : ∀ j≤2*H,Shape M B (x (b+j))
  cap : ∀ j≤2*H,x (b+j)≤ M^7
  again : ∀ j,j+1< H → ∃ i≤ H+1, Distinct M B (x (b+j+i))

lemma part (s : Chain x) (m : 256≤ M) (z : B^degree≤ M^(degree+1)) (h : 0< H)
    (v : SigmaTrio.Rich M B H x c) (w : c+(3*H+3)≤ n) (d : x n≤ M^7) :
    ∃ b,c≤ b ∧ b≤ c+(H+1) ∧ Block M B H x b := by
  obtain ⟨q,t,g⟩ := v.2 0 (by omega)
  rw [Nat.add_zero] at g
  refine ⟨c+q,by omega,by omega,g,m,z,?_,?_,?_⟩
  · intro j e
    rw [add_assoc]
    exact v.1.1 _ (by omega)
  · intro j e
    exact (s.inc.monotone (by omega)).trans d
  · intro j e
    rw [add_assoc c q]
    exact v.2 (q+j) (by omega)

lemma Block.run (s : Chain x) (v : Block M B H x b) (e : i≤ H)
    (g : Distinct M B (x (b+i))) : Run M B H x (b+i) := by
  refine ⟨g,⟨by have := s.gt (b+i);omega,v.cap _ (by omega)⟩,?_⟩
  intro j t
  rw [← add_assoc (b+i),add_assoc b i]
  apply adjacent s v.big (v.cap _ (by omega)) v.band (v.source _ (by omega))
  rw [add_assoc]
  exact v.source _ (by omega)

#print axioms Block
#print axioms part
#print axioms Block.run
end
end SigmaLilac

/-! Produce many disjoint starts retaining a second radius. -/

namespace SigmaLilac
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}
open SigmaSail (Shape Run Possible Row Returns sizes bracket adjacent)
open SigmaPoplar (Split)
open SigmaHeavy (radius)

def starts (M B H : ℕ) (x : ℕ → ℕ) (n : ℕ) :=
  (range (n+1)).filter fun b => b+H≤ n ∧ Block M B H x b

lemma count (s : Chain x) (m : 256≤ M) (z : B^degree≤ M^(degree+1)) (h : 0< H)
    (v : SigmaTrio.Many M B H x b n) (d : x n≤ M^7) :
    M<2*(starts M B H x n).card := by
  obtain ⟨c,_,u,g⟩ := v
  let f := fun j => c+j*(3*H+3)
  let S := (range (2*M)).filter fun i => SigmaTrio.Rich M B H x (f i)
  have bounds (i : ℕ) (p : i∈S) : f i+(3*H+3)≤ n := by
    have t := Nat.mul_le_mul_right (3*H+3) (mem_range.mp (mem_filter.mp p).1)
    rw [Nat.succ_mul] at t
    unfold f
    omega
  choose! w t using fun i (p : i∈S) => part s m z h (mem_filter.mp p).2 (bounds i p) d
  refine lt_of_lt_of_le g (Nat.mul_le_mul_left _ (card_le_card_of_injOn w ?_ ?_))
  · intro i p
    obtain ⟨_,e,j⟩ := t i p
    have := bounds i p
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,j⟩
  intro i p j r e
  obtain ⟨a,q,_⟩ := t i p
  obtain ⟨a',q',_⟩ := t j r
  refine SigmaTrio.disjoint (c:=c) (i:=i) (j:=j) (L:=3*H+3)
    (u:=w i-f i) (v:=w j-f j) (by omega) (by omega) ?_
  change f i+(w i-f i)=f j+(w j-f j)
  omega

def Level (x : ℕ → ℕ) (M H k n : ℕ) :=
  M=H^k ∧ M<2*(starts M (H^(k+16)) H x n).card

lemma level (s : Chain x) (r : Returns x) (L : ℕ) :
    ∃ M H k n,L< M ∧ L< H ∧ L< k ∧ Level x M H k n := by
  obtain ⟨D,t⟩ := SigmaTrio.endpoint
  let k := max (L+1) (max D (max 8 (16*degree)))
  have e : L< k ∧ D≤ k ∧ 8≤ k ∧ 16*degree≤ k := by unfold k;omega
  obtain ⟨T,h⟩ := t k e.2.1
  let W := max (max (L+1) 256) (max T (2^(10*(k+3)+1)))
  obtain ⟨n,w,v⟩ := r (2*(k+3)) (by omega) (W^(k+3))
  let H := radius k n
  have f : W≤ H := (Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr w
  have u : n < (H+1)^(k+3) :=
    lt_of_not_ge fun e => Nat.not_succ_le_self H ((Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr e)
  have g : H^(k+3)≤ n := Nat.pow_nthRoot_le (.inl (by omega : k+3≠0))
  unfold W at f
  have p := bracket (k+3) (by omega) (by omega : 2^(10*(k+3)+1)≤ H) u v
  have m := h H (by omega) x s _ _ (Nat.sub_add_cancel g).le p
  have bh : H≤ H^k := Nat.le_self_pow (by omega) _
  refine ⟨H^k,H,k,n,by omega,by omega,e.1,rfl,?_⟩
  apply count s (by omega) (sizes k e.2.2.2 (by omega)) (by omega) m
  apply p.trans
  rw [←pow_mul,←pow_succ',←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms starts
#print axioms count
#print axioms Level
#print axioms level
end
end SigmaLilac

/-! Obtain a dense set of starting points at arbitrarily large levels. -/

namespace SigmaLilac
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
open SigmaSail (Returns)
open SigmaMyrtle (Starts key)
open SigmaQuota (Cells)
open SigmaOrchid (Marked)

lemma choose (s : Chain x) (r : Returns x) :
    ∃ M H K J : ℕ → ℕ,StrictMono M ∧ (∀ i,i< H i) ∧ (∀ i,i< K i) ∧
      ∀ i,Level x (M i) (H i) (K i) (J i) := by
  choose M H K J m h k g using level s r
  let t : ℕ → ℕ := Nat.rec 0 (fun _ y => M y)
  have d : StrictMono t := strictMono_nat_of_lt_succ fun i => m (t i)
  exact ⟨M ∘ t,H ∘ t,K ∘ t,J ∘ t,strictMono_nat_of_lt_succ fun i => m (t (i+1)),
    fun i => lt_of_le_of_lt (d.id_le i) (h _),fun i => lt_of_le_of_lt (d.id_le i) (k _),fun _ => g _⟩

def selections (x M H K J : ℕ → ℕ) : Set ℕ :=
  {i | pos i∈starts (M (first i)) (H (first i)^(K (first i)+16)) (H (first i)) x (J (first i))}

lemma dense (d : StrictMono M) (g : ∀ i,Level x (M i) (H i) (K i) (J i)) :
    ¬Thin (M ∘ first) (selections x M H K J) := by
  intro e
  obtain ⟨n,h⟩ := (d.tendsto_atTop.eventually (e 2)).exists
  let A := starts (M n) (H n^(K n+16)) (H n) x (J n)
  have v : Function.Injective (Nat.pair n) := by
    intro i j t
    simpa only [pos,Nat.unpair_pair] using congrArg pos t
  have w := h (A.image (Nat.pair n)) (by
    intro j b
    obtain ⟨i,k,rfl⟩ := mem_image.mp b
    simpa only [selections,first,pos,Set.mem_ofPred_eq,Nat.unpair_pair,Function.comp_apply,and_true]
      using k)
  rw [card_image_of_injective _ v] at w
  exact (g n).2.not_ge w.le

#print axioms choose
#print axioms selections
#print axioms dense
end
end SigmaLilac

/-! Retain two radii on a full ultrafilter. -/

namespace SigmaLilac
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
open SigmaSail (Returns)
open SigmaMyrtle (Starts key)
open SigmaQuota (Cells)
open SigmaOrchid (Marked)

structure Batch (u : Ultrafilter ℕ) (x M H K p : ℕ → ℕ) : Prop where
  chain : Chain x
  top : Tendsto M u atTop
  full : Full u M
  long : Tendsto H u atTop
  tight : Tendsto K u atTop
  scale : ∀ i,M i=H i^K i
  inject : ∀ i j,M i=M j → p i=p j → i=j
  runs : ∀ᶠ i in u,Block (M i) (H i^(K i+16)) (H i) x (p i)

lemma batch (s : Chain x) (r : Returns x) :
    ∃ (u : Ultrafilter ℕ) (M H K p : ℕ → ℕ),Batch u x M H K p := by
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


lemma Batch.sample (s : Batch u x M H K p) : SigmaSail.Sample u x M H K p := by
  refine ⟨s.chain,s.top,s.full,s.long,s.tight,s.scale,s.inject,?_⟩
  filter_upwards [s.runs] with i e
  simpa only [add_zero] using e.run s.chain (Nat.zero_le (H i)) (by simpa using e.triple)

#print axioms Batch
#print axioms batch
#print axioms Batch.sample
end
end SigmaLilac

/-! Make the original distinct prime triple available whenever the selected row is a cell. -/

namespace SigmaLilac
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}
open SigmaSail (Shape Run Possible Row Returns sizes bracket adjacent)
open SigmaPoplar (Split)

def Good (M B n t : ℕ) :=
  ∃ a q r y b,Row M n t a q r y b ∧
    (SigmaQuota.Cell M a q r y b → Distinct M B n ∧ Split M B n a q r)

lemma distinct (s : Chain x) (h : Distinct M B (x i)) (m : 256≤ M)
    (c : 3*x i≤ M^8) (z : B^degree≤ M^(degree+1))
    (o : 0< b) (j : y.Prime) (v : M< y) (t : x (i+1)=b*y^2) :
    Good M B (x i) (x (i+1)) := by
  have h' := h
  obtain ⟨a,q,r,pq,p,rp,e,f,g,_,_,_,l,a₁,k,q₁,d,r₁,n⟩ := h
  have u := SigmaSail.square pq p rp e f g n s t
  rw [n] at c
  refine ⟨a,q,r,y,b,⟨pq,p,.inr rp,n,t,.inl ⟨n,.inr ⟨?_,?_⟩⟩⟩,fun _ => ⟨h',pq,p,rp,e,f,g,⟨l,a₁.le⟩,⟨k,q₁.le⟩,⟨d,r₁.le⟩,n⟩⟩
  · exact ⟨pq,p,rp,j,⟨e,f,g⟩,v.le,o,⟨l.le,k.le,d.le,(Nat.pow_le_pow_left a₁.le _).trans z,
      (Nat.pow_le_pow_left q₁.le _).trans z,(Nat.pow_le_pow_left r₁.le _).trans z⟩,u.symm⟩
  exact ⟨by omega,m,p,pq,rp,j,o,e.symm,f.symm,g.symm,k,d,v,c,u⟩

lemma allowed (s : Chain x) (m : 256≤ M) (c : x i≤ M^7)
    (z : B^degree≤ M^(degree+1)) (h : Shape M B (x i)) (e : Shape M B (x (i+1))) :
    Good M B (x i) (x (i+1)) := by
  have v : 3*x i≤ M^8 := by
    rw [show (8:ℕ)=7+1 from rfl,pow_succ']
    exact Nat.mul_le_mul (by omega) c
  have j : x i≤ M^8 := (Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans v
  obtain ⟨b,y,o,p,d,t⟩ := SigmaTrio.witness e.1 e.2
  rcases h with ⟨r,⟨a,q,g,k,n,_,f⟩|h⟩
  · have cp := (Nat.coprime_primes g k).mpr n
    have w := r q k.one_lt (by rw [f];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
    rw [f] at j
    refine ⟨a,q,1,y,b,⟨g,k,.inl rfl,by rwa [mul_one],t,.inl ⟨by rwa [mul_one],.inl ⟨rfl,?_⟩⟩⟩,fun e => (Nat.not_prime_one e.pr).elim⟩
    exact ⟨by omega,m,k,g,p,o,n.symm,w,d,one_pos,by rwa [one_mul],
      by rw [←t,s.edge,f,step_formula g k cp,one_mul]⟩
  rcases SigmaTrio.divide h with u|⟨a,q,u⟩
  · exact distinct s u m v z o p d t
  have g := u.high
  have co : q.Coprime (2^2) :=
    (u.base.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd (by decide : 0<2) f).not_gt
      (by omega))).pow_right _
  rw [u.eq] at j
  refine ⟨a,q,q,y,b,⟨u.top,u.base,.inr u.base,u.eq.trans (by ring),t,.inr ?_⟩,fun e => (e.dis.2.2 rfl).elim⟩
  exact ⟨rfl,u.eq,u.base,u.top,(Nat.coprime_primes u.base u.top).mpr u.diff.symm,
    g,co,j,p,d,o,by rw [←t];exact u.next s⟩

#print axioms Good
#print axioms distinct
#print axioms allowed
end
end SigmaLilac

/-! Give full density to level-position pairs when shifts are injective on a large set. -/

namespace SigmaLilac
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
open SigmaSail (Returns)
open SigmaMyrtle (Starts key)
open SigmaQuota (Cells)
open SigmaOrchid (Marked)
open SigmaSail (states Interior)
open SigmaMyrtle (Array fst snd push)
open SigmaTrio (Distinct)
open SigmaPoplar (Split)
open SigmaVojta
open SigmaLookup (Base)
open SigmaTri (cl)
open SigmaSail (All)

def Separate (u : Ultrafilter ℕ) (M p : ℕ → ℕ) :=
  ∃ P : ℕ → Prop,(∀ᶠ i in u,P i) ∧
    ∀ i j,P i → P j → M i=M j → p i=p j → i=j

lemma Separate.full (s : Separate u M p) (f : Full u M) : Full (u.map (key M p)) first := by
  obtain ⟨P,e,j⟩ := s
  intro S h w
  have m : {i | key M p i∈S ∧ P i}∈u := by
    apply Ultrafilter.mem_coe.mp
    exact (push.mp (show ∀ᶠ i in u.map (key M p),i∈S from Ultrafilter.mem_coe.mpr h)).and e
  apply f _ m
  intro k
  filter_upwards [w k] with n g
  intro T a
  have r := g (T.image (key M p)) (by
    intro b e
    obtain ⟨i,t,rfl⟩ := mem_image.mp e
    exact ⟨(a i t).1.1,(fst ..).trans (a i t).2⟩)
  have d : Set.InjOn (key M p) T := by
    intro i u k v t
    exact j i k (a i u).1.2 (a k v).1.2 (by simpa using congrArg first t)
      (by simpa using congrArg pos t)
  rwa [card_image_of_injOn d] at r

lemma Batch.separate (s : Batch u x M H K p) : Separate u M p :=
  ⟨fun _ => True,.of_forall fun _ => trivial,fun i j _ _ => s.inject i j⟩

lemma Separate.add (s : Separate u M p) (n : ℕ) : Separate u M (fun i => p i+n) := by
  obtain ⟨P,t,v⟩ := s
  exact ⟨P,t,fun _ _ a b c e => v _ _ a b c (Nat.add_right_cancel e)⟩

#print axioms Separate
#print axioms Separate.full
#print axioms Batch.separate
#print axioms Separate.add
end
end SigmaLilac

/-! The extra radius supplies the sample hypothesis for every distinct-prime cell at a separated shift. -/

namespace SigmaLilac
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
open SigmaSail (Returns)
open SigmaMyrtle (Starts key)
open SigmaQuota (Cells)
open SigmaOrchid (Marked)
open SigmaSail (states Interior)
open SigmaMyrtle (Array fst snd push)
open SigmaTrio (Distinct)
open SigmaPoplar (Split)
open SigmaVojta
open SigmaLookup (Base)
open SigmaTri (cl)
open SigmaSail (All)

lemma Batch.mark (s : Batch u x M H K p) (v : ∀ᶠ i in u,m i≤ H i)
    (d : Separate u M (fun i => p i+m i)) :
    Marked u x M (fun i => x (p i+m i)) (fun i => x (p i+m i+1)) := by
  have z : ∀ᶠ i in u, Good (M i) (H i^(K i+16)) (x (p i+m i)) (x (p i+m i+1)) := by
    filter_upwards [s.runs,v,s.long.eventually (eventually_gt_atTop 0)] with i g e h
    apply allowed s.chain g.big (g.cap _ (by omega)) g.band (g.source _ (by omega))
    rw [add_assoc]
    exact g.source _ (by omega)
  choose! a q r y b w using fun i (h : Good (M i) (H i^(K i+16))
    (x (p i+m i)) (x (p i+m i+1))) => h
  refine ⟨a,q,r,y,b,z.mono fun i h => (w i h).1,?_⟩
  intro t
  refine ⟨H,K,fun i => p i+m i,
    ⟨s.chain,s.top,d.full s.full,s.long,s.tight,.of_forall s.scale,?_⟩,?_⟩
  · filter_upwards [s.runs,v,z,t] with i g e h k
    exact g.run s.chain e ((w i h).2 k).1
  filter_upwards [z,t] with i h k
  exact ((w i h).2 k).2

lemma Batch.follow (s : Batch u x M H K p) (v : Interior u H m)
    (d : Separate u M (fun i => p i+m i)) :
    ∀ j,Marked u x M (states x p m j) (states x p m (j+1)) := by
  intro j
  have k := d.add j
  simp only [add_assoc] at k
  unfold states
  simpa only [add_assoc] using s.mark ((v j).mono fun _ h => h.le) k

#print axioms Batch.mark
#print axioms Batch.follow
end
end SigmaLilac

/-! Every separated interior shift has finite transcendence rank with one common bound. -/

namespace SigmaLilac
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
open SigmaSail (Returns)
open SigmaMyrtle (Starts key)
open SigmaQuota (Cells)
open SigmaOrchid (Marked)
open SigmaSail (states Interior)
open SigmaMyrtle (Array fst snd push)
open SigmaTrio (Distinct)
open SigmaPoplar (Split)
open SigmaVojta
open SigmaLookup (Base)
open SigmaTri (cl)
open SigmaSail (All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaLookup (rate_top)

def SpanBound (l : Tendsto M u atTop) (n : ℕ) (V : ℕ → ℕ → ℕ) :=
  ∃ T : Finset (U u), T.card ≤ n ∧
    (∀ x∈cl ((Base l : Set (U u))∪(T:Set (U u))),x∈small (rate_top l)) ∧
    ∀ j,All u (cl ((Base l : Set (U u))∪(T:Set (U u)))) (V j)

theorem Batch.recover (s : Batch u x M H K p) (miss : ∀ i,¬Squarefree (x i)) :
    ∃ n : ℕ,∀ m : ℕ → ℕ, Interior u H m → Separate u M (fun i => p i+m i) →
      SpanBound s.top n (states x p m) := by
  obtain ⟨n,w⟩ := SigmaOrchid.track s.top miss 7
  refine ⟨n,?_⟩
  intro m v d
  apply w _ _ (s.follow v d)
  filter_upwards [s.runs,v 0] with i e h
  exact ⟨lt_trans zero_lt_one (s.chain.gt _),e.cap _ (by omega)⟩

theorem Batch.base (s : Batch u x M H K p) (miss : ∀ i,¬Squarefree (x i)) :
    ∃ n, SpanBound s.top n (fun j i => x (p i+j)) := by
  obtain ⟨n,e⟩ := s.recover miss
  have h : Interior u H (fun _ => 0) := by
    intro j
    simpa using s.long.eventually (eventually_gt_atTop j)
  have t := e _ h s.separate
  unfold states at t
  exact ⟨n,by simpa only [zero_add] using t⟩

#print axioms SpanBound
#print axioms Batch.recover
#print axioms Batch.base
end
end SigmaLilac
