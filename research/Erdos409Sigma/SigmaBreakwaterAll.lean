import SigmaRoadsteadAll

/-! Retain both directions of the motion on the joined sample, leaving
the choice of direction for the subsequent limiting argument. -/

namespace SigmaBreakwater
noncomputable section
open Filter
open scoped Classical Topology
open SigmaMarsh (Sample)
open SigmaTri (first)
open SigmaBay (origin)
open SigmaFrith (Rare)
open SigmaCoast (Cross Moving prices)
open SigmaEcho (join together repeated tends joined often)

variable {u v : Ultrafilter ℕ} {V H K p x M a q r y : ℕ → ℕ} {d : ℕ}

def Bank (_l : Tendsto M v atTop) (a q r y : ℕ → ℕ) : Prop :=
  ∃ (w u : Ultrafilter ℕ) (W : ℕ → ℕ) (L : Tendsto W u atTop)
    (ε : ℕ → ℝ) (A Q R Y : ℕ → ℕ → ℕ),
    v=together w u ∧ M=repeated W ∧ a=join A ∧ q=join Q ∧ r=join R ∧ y=join Y ∧
    Tendsto ε w (nhds 0) ∧ (∀ i,0<ε i) ∧
    (∀ i,Moving L (ε i) (A i) (Q i) (R i) (Y i)) ∧
    (∀ i,Moving L (ε i) (A i) (R i) (Q i) (Y i))

lemma Bank.flip {l : Tendsto M v atTop} (b : Bank l a q r y) : Bank l a r q y := by
  obtain ⟨w,s,W,L,ε,A,Q,R,Y,h,k,f,g,t,j,e,p₀,b,c⟩ := b
  exact ⟨w,s,W,L,ε,A,R,Q,Y,h,k,f,t,g,j,e,p₀,c,b⟩

theorem line (s : Sample u x V H K p) (_dp : 0< d)
    (d₀ : ∀ i,x (K i+V i+H i)^(2*d)≤ V i^(14*d-1)) :
    ∃ (v : Ultrafilter ℕ) (M π m a q r y b : ℕ → ℕ) (l : Tendsto M v atTop),
      Cross u v V M π m ∧
      Bank l a q r y ∧
      Rare v x M (fun i => p (π i)+m i) a q r y b ∧
      (∀ᶠ i in v,x (p (π i)+m i)^(2*d)≤ M i^(14*d-1)) := by
  obtain ⟨f,z,T,v,t,w⟩ := SigmaSounding.bundle s
  let L := s.top.comp w.samples.head
  obtain ⟨C,j⟩ := SigmaLagoon.universal 8 L
  obtain ⟨ε,h,e⟩ := prices
  choose π m a q r y b g k c i o using fun n => SigmaRoadstead.select s w d₀ j (e n).1 (e n).2
  let v₀ := hyperfilter ℕ
  let p₀ := fun i => p (join π i)+join m i
  let M₀ := repeated (V ∘ first t)
  let u₀ := together v₀ v
  have z := Cross.roll (w:=v₀) g
  have b₀ := z.wide s
  have input : ∀ᶠ j in u₀,origin x p₀ j=join a j*(join q j*join r j)^2 := by
    apply often.mpr
    simp only [origin,p₀,joined]
    exact .of_forall fun n => (k n).input
  have cap : ∀ᶠ j in u₀,x (p₀ j)^(2*d)≤ M₀ j^(14*d-1) := by
    apply often.mpr
    simp only [p₀,M₀,repeated,joined]
    exact .of_forall c
  refine ⟨u₀,M₀,join π,join m,join a,join q,join r,join y,join b,tends v₀ L,z,
    ⟨v₀,v,_,L,ε,a,q,r,y,rfl,rfl,rfl,rfl,rfl,rfl,h,fun n => (e n).1,i,o⟩,⟨b₀,?_,input,?_,?_⟩,cap⟩
  · apply often.mpr
    simp only [M₀,repeated,joined]
    exact .of_forall fun n => (k n).split
  · apply often.mpr
    simp only [joined]
    exact .of_forall fun n => (k n).step
  · apply often.mpr
    simp only [origin,M₀,repeated,joined]
    exact .of_forall fun n => (k n).cap

#print axioms Bank
#print axioms Bank.flip
#print axioms line

end
end SigmaBreakwater

