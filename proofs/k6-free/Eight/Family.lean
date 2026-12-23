import Eight.Reference

/-! # Minimum states with a fixed part outside the reference set -/
open Finset Relation
open BK9.K6Free (markSet markSet_subset self_mem_markSet exists_terminal)
namespace BK9.Eight
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {s t : State V} {x p : V}

omit [Fintype V] in
theorem High.partition (hx : High G U s.1 s.2 x) :
    Disjoint s.1 s.2 ∧ s.1 ∪ s.2 = U := by
  have e := hx.2.1.insert_left_union
  rw [insert_erase hx.1] at e
  refine ⟨disjoint_left.mpr fun a ha hb => ?_,e⟩
  by_cases n : a = x
  · exact hx.2.1.notMem_right (n ▸ hb)
  exact disjoint_left.mp hx.2.1.2.2.1 (mem_erase.mpr ⟨n,ha⟩) hb

structure World (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) extends Setup G U where
  ref : State V
  root : State V
  active : ∃ x, High G U ref.1 ref.2 x
  terminal : ∀ s, ReflTransGen (Step G U) ref s → ReflTransGen (Step G U) s ref
  start : ReflTransGen (Step G U) ref root
  least : ∀ s, ReflTransGen (Step G U) ref s → (root.1 \ ref.2).card ≤ (s.1 \ ref.2).card

theorem Setup.world (h : Setup G U) : Nonempty (World G U) := by
  classical
  obtain ⟨x,A,R,ho⟩ := exists_optimal h.crit
  have init : ∃ y, High G U (insert x A,R).1 (insert x A,R).2 y :=
    ⟨x,mem_insert_self _ _,by rw [erase_insert ho.1.notMem_left]; exact ho⟩
  obtain ⟨r,tr,term⟩ := exists_terminal (Step G U) (insert x A,R)
  obtain ⟨s,hs,least⟩ := exists_min_image
    (univ.filter fun s : State V => ReflTransGen (Step G U) r s)
    (fun s => (s.1 \ r.2).card) ⟨r,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  exact ⟨⟨h,r,s,exists_high_of_reach h.crit h.deg h.free init tr,term,(mem_filter.mp hs).2,
    fun a ha => least a (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩⟩

namespace World
variable (w : World G U)

def B := w.root.1 \ w.ref.2
def Swap (s t : State V) : Prop :=
  ∃ x p, High G U s.1 s.2 x ∧ Permitted G U (markSet G s.2 x) p ∧
    x ∈ w.ref.2 ∧ p ∈ w.ref.2 ∧ t = move s x p
def Valid (s : State V) := ReflTransGen w.Swap w.root s

theorem info (hs : w.Valid s) : ReflTransGen (Step G U) w.ref s ∧ s.1 \ w.ref.2 = w.B := by
  induction hs with
  | refl => exact ⟨w.start,rfl⟩
  | @tail a b _ st ih =>
    obtain ⟨x,p,hx,hp,u,v,rfl⟩ := st
    refine ⟨ih.1.tail ⟨x,p,hx,hp,rfl,rfl⟩,?_⟩
    rw [← ih.2]
    ext
    simp only [move,mem_sdiff,mem_erase,mem_insert]
    grind

theorem someHigh (hs : w.Valid s) : ∃ x, High G U s.1 s.2 x :=
  exists_high_of_reach w.crit w.deg w.free w.active (w.info hs).1

theorem part (hs : w.Valid s) : Disjoint s.1 s.2 ∧ s.1 ∪ s.2 = U := by
  obtain ⟨x,hx⟩ := w.someHigh hs
  exact hx.partition

theorem track (hs : w.Valid s) (hx : High G U s.1 s.2 x)
    (ht : ReflTransGen (Step G U) w.ref t) : Slot G U (markSet G s.2 x) t := by
  obtain ⟨p,_,hp⟩ := hx.2.exists_permitted_three w.crit w.deg w.free (Subset.refl _)
    (by rw [(hx.2.mark_clique w.crit w.deg w.free).1.2]; decide)
  have path := (w.terminal (move s x p) ((w.info hs).1.tail ⟨x,p,hx,hp,rfl,rfl⟩)).trans ht
  clear ht
  induction path with
  | refl => exact slot_start w.toSetup hx hp
  | tail _ st ih => exact slot_step w.toSetup (hx.2.mark_clique w.crit w.deg w.free).1 ih st

theorem inRef (hs : w.Valid s) (hx : High G U s.1 s.2 x) : x ∈ w.ref.2 := by
  by_contra n
  obtain ⟨z,_,_,T⟩ := w.track hs hx .refl
  obtain ⟨p,hp,u⟩ := hx.2.exists_permitted_three w.crit w.deg w.free
    (erase_subset _ _) T.2.1.ge
  have v := T.1 hp
  have m := w.least (move s x p) ((w.info hs).1.tail ⟨x,p,hx,u,rfl,rfl⟩)
  have e : (move s x p).1 \ w.ref.2 = (s.1 \ w.ref.2).erase x := by
    ext
    simp only [move,mem_sdiff,mem_erase,mem_insert]
    grind
  rw [e, (w.info hs).2] at m
  have xx : x ∈ w.B := (w.info hs).2 ▸ mem_sdiff.mpr ⟨hx.1,n⟩
  exact (card_erase_lt_of_mem xx).not_ge m

theorem base (hs : w.Valid s) : w.B ⊆ s.1 := by rw [← (w.info hs).2]; exact sdiff_subset

theorem neigh (hs : w.Valid s) (hx : High G U s.1 s.2 x) :
    anchors G s.1 x ⊆ w.B := by
  obtain ⟨z,hz,_,T⟩ := w.track hs hx .refl
  obtain ⟨_,ha⟩ := w.active
  have xr := w.inRef hs hx
  have xz : x ≠ z := fun e => disjoint_left.mp ha.partition.1 hz (e ▸ xr)
  intro v hv
  obtain ⟨a,b⟩ := mem_anchors.mp hv
  rw [← (w.info hs).2]
  refine mem_sdiff.mpr ⟨a,fun c => ?_⟩
  have d := T.2.2.2 x (mem_erase.mpr ⟨xz,self_mem_markSet⟩) v c b
  exact disjoint_left.mp (w.part hs).1 a
    ((mem_insert.mp (markSet_subset (mem_erase.mp d).2)).resolve_left b.ne.symm)

theorem outside {v : V} (hv : v ∈ w.B) : v ∉ w.ref.2 := (mem_sdiff.mp hv).2

end World
end BK9.Eight
