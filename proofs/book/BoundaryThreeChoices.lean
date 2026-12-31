import BoundaryBypass

/-! # Three colours and three possible equations -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection
variable {u z : V → ℤ} {K M N : ℕ → ℤ}

def Fits (A : Finset V) (w : V → ℤ) (K : ℕ → ℤ) (c : V → ℕ) :=
  ∀ a, a < 4 → total A w c a = K a

theorem unique_fit (n : w x ≠ 0) (i : x ∈ A) (k : a < 4)
    (f : Fits A w K (update c x a)) (g : Fits A w K (update c x b)) : a = b := by
  have s := (f a k).trans (g a k).symm
  rw [erase_total (d := c) i (fun _ h => update_of_ne h _ _),
    erase_total (c := update c x b) (d := c) i (fun _ h => update_of_ne h _ _),
    update_self,update_self] at s
  by_contra l
  simp [Ne.symm l,n] at s

theorem three_slots (J : Finset ℕ) (p q r : ℕ → Prop) (size : 3 ≤ J.card)
    (atMost : ∀ a ∈ J, ∀ b ∈ J, (p a ∧ p b ∨ q a ∧ q b ∨ r a ∧ r b) → a = b)
    (cover : ∀ a ∈ J, p a ∨ q a ∨ r a) :
    ∃ i ∈ J, ∃ j ∈ J, ∃ k ∈ J, p i ∧ q j ∧ r k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ J = {i,j,k} := by
  obtain ⟨T,h,l⟩ := exists_subset_card_eq size
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp l
  have m := h (show a ∈ ({a,b,c} : Finset ℕ) by simp)
  have n := h (show b ∈ ({a,b,c} : Finset ℕ) by simp)
  have o := h (show c ∈ ({a,b,c} : Finset ℕ) by simp)
  have all : (∃ i ∈ J, p i) ∧ (∃ j ∈ J, q j) ∧ (∃ k ∈ J, r k) := by
    have := atMost a m b n
    have := atMost a m c o
    have := atMost b n c o
    have := cover a m
    have := cover b n
    have := cover c o
    grind
  obtain ⟨⟨i,im,ip⟩,⟨j,jm,jq⟩,⟨k,km,kr⟩⟩ := all
  have eq : J = {i,j,k} := by
    ext v
    simp only [mem_insert,mem_singleton]
    constructor
    · intro l
      rcases cover v l with u|u|u
      · exact .inl (atMost _ l _ im (.inl ⟨u,ip⟩))
      · exact .inr (.inl (atMost _ l _ jm (.inr (.inl ⟨u,jq⟩))))
      exact .inr (.inr (atMost _ l _ km (.inr (.inr ⟨u,kr⟩))))
    rintro (rfl|rfl|rfl) <;> assumption
  refine ⟨i,im,j,jm,k,km,ip,jq,kr,?_,?_,?_,eq⟩ <;>
    intro e <;> rw [eq,e] at size <;> simp at size <;>
    have := card_insert_le j ({k} : Finset ℕ) <;> simp at this <;> grind

def triple (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (w u z : V → ℤ) (v : V) :=
  z x * combine G x w u v + w x * u x * z v

theorem triple_count (i : x ∈ A) (p : FourOn G (A.erase x) c)
    (small : degIn G A x ≤ 1) (nw : w x ≠ 0) (nu : u x ≠ 0) (nz : z x ≠ 0)
    (h : ∀ b, FourOn G A (update c x b) →
      Fits A w K (update c x b) ∨ Fits A u M (update c x b) ∨ Fits A z N (update c x b))
    (k : a < 4) :
    total (A.erase x) (triple G x w u z) c a =
      z x * (u x * K a + w x * M a - w x * u x) + w x * u x * N a := by
  let E := anchors G (A.erase x) x
  let J := range 4 \ E.image c
  have le : E.card ≤ 1 := (degIn_mono (G := G) (erase_subset ..) x).trans small
  have inj : Set.InjOn c ↑E := fun _ m _ n _ => card_le_one.mp le _ m _ n
  have sub : E.image c ⊆ range 4 :=
    image_subset_iff.mpr fun _ j => mem_range.mpr (p.bound _ (mem_anchors.mp j).1)
  have eq : J.card + E.card = 4 := by
    have t := card_sdiff_add_card_eq_card sub
    rw [card_range,card_image_iff.mpr inj] at t
    exact t
  have good (b) (j : b ∈ J) : FourOn G A (update c x b) := by
    obtain ⟨l,n⟩ := mem_sdiff.mp j
    constructor
    · intro v m
      by_cases e : v = x
      · subst v; simpa using mem_range.mp l
      rw [update_of_ne e]; exact p.bound _ (mem_erase.mpr ⟨e,m⟩)
    intro v m t o adj
    by_cases e : v = x
    · subst v; rw [update_self,update_of_ne adj.ne.symm]
      exact fun g => n (mem_image.mpr ⟨_,mem_anchors.mpr ⟨mem_erase.mpr ⟨adj.ne.symm,o⟩,adj⟩,g.symm⟩)
    rw [update_of_ne e]
    by_cases f : t = x
    · subst t; rw [update_self]
      exact fun g => n (mem_image.mpr ⟨_,mem_anchors.mpr ⟨mem_erase.mpr ⟨e,m⟩,adj.symm⟩,g⟩)
    rw [update_of_ne f]; exact p.valid _ (mem_erase.mpr ⟨e,m⟩) _ (mem_erase.mpr ⟨f,o⟩) adj
  obtain ⟨b,_,d,_,f,_,l,m,n,bd,bf,df,slots⟩ := three_slots J
    (fun b => Fits A w K (update c x b)) (fun b => Fits A u M (update c x b))
    (fun b => Fits A z N (update c x b)) (by omega) (by
      intro j t r _ o
      have bound := mem_range.mp (mem_sdiff.mp t).1
      rcases o with o|o|o
      · exact unique_fit nw i bound o.1 o.2
      · exact unique_fit nu i bound o.1 o.2
      exact unique_fit nz i bound o.1 o.2) (fun b j => h b (good b j))
  have count : (if b = a then (1 : ℤ) else 0) + (if d = a then 1 else 0) +
      (if f = a then 1 else 0) + (∑ v ∈ E, if c v = a then 1 else 0) = 1 := by
    rw [← sum_image inj (f := fun j => if j = a then (1 : ℤ) else 0)]
    have split := sum_sdiff sub (f := fun j => if j = a then (1 : ℤ) else 0)
    change (∑ j ∈ J, _) + _ = _ at split
    rw [slots,sum_insert (by simp [bd,bf]),sum_insert (by simp [df]),sum_singleton,← add_assoc] at split
    simpa [k] using split
  have form : total (A.erase x) (triple G x w u z) c a =
      z x * total (A.erase x) (combine G x w u) c a +
      w x * u x * total (A.erase x) z c a := by
    simp only [total,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    split <;> simp [triple]
  have term (v : V → ℤ) (F : ℕ → ℤ) (b) (fit : Fits A v F (update c x b)) :
      F a = total (A.erase x) v c a + v x * (if b = a then 1 else 0) := by
    rw [← fit a k,erase_total (d := c) i (fun _ g => update_of_ne g _ _),update_self]
  rw [form,formula,term w K _ l,term u M _ m,term z N _ n]
  unfold E at count
  linear_combination -(w x * u x * z x) * count

#print axioms triple_count
end ReturnTree
end ThreeEdges.Boundary
