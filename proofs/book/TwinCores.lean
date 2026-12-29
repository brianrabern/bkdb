import BoundaryReduction

/-! # The two equality constraints have separated private regions -/
namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {K F I : SimpleGraph V} [DecidableRel K.Adj]
    {S B D U T R : Finset V} {w u z v t : V}

namespace Boundary
variable (h : Boundary K T S B w u z v t)
include h

theorem split (three : degIn K B w = 3) : Split K B S w := by
  rcases (rigid h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt)).2 with s | s
  · have := s.two
    omega
  exact s

theorem one_core [Finite V] (three : degIn K B w = 3)
    (low : ∀ y ∈ B, (∃ i ∈ insert w S, K.Adj i y) → degIn K T y = 4) :
    ∃ U F, Core K F B (insert z (anchors K B w)) U w ∧ t ∉ U := by
  classical
  obtain ⟨D,d,zd,nw,_,miss⟩ := h.force_colours low
  have eq : insert z (anchors K B w) = D := by
    apply eq_of_subset_of_card_le (insert_subset zd nw)
    rw [card_insert_of_notMem (show z ∉ anchors K B w from fun k => h.miss (mem_anchors.mp k).2),
      d.size,show (anchors K B w).card = 3 from three]
  rw [eq]
  obtain ⟨U,F,c⟩ := d.extract h.wb (colOn_of_subgraph (h.crit.vertex w h.wt)
    (by rw [h.cov]; exact subset_union_right) (fun _ _ _ _ e => e))
  refine ⟨U,F,c,fun tu => ?_⟩
  obtain ⟨vs,tb,vt⟩ := mem_cutEdges.mp h.vt
  have small : degIn K B t < degIn K T t := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset_filter _ h.sub)).mpr
      ⟨v,mem_anchors.mpr ⟨h.all.ge (mem_union_left _ (mem_insert_of_mem vs)),vt.symm⟩,
        fun k => disjoint_left.mp h.dis vs (mem_anchors.mp k).1⟩
  rw [low t tb ⟨v,mem_insert_of_mem vs,vt⟩] at small
  exact small.not_ge ((c.crit.min_degree tu).trans (card_le_card (c.interior tb (miss three))))

/-- On deleting an edge inside B we can no longer have w=z=t
in colour. The four ends in S would use all four colours. -/
theorem changed (three : degIn K B w = 3) {i j : V} (ib : i ∈ B) (jb : j ∈ B)
    {c : V → ℕ} (p : FourOn (K.deleteEdges {s(i,j)}) T c)
    (wz : c w = c z) (wt : c w = c t) : False := by
  have q := h.split three
  have st : S ⊆ T := (subset_insert ..).trans (subset_union_left.trans h.all.ge)
  have ok (a) (ha : a ∈ S) (b) (hb : b ∈ T) (e : K.Adj a b) : c a ≠ c b := by
    apply p.valid _ (st ha) _ hb
    refine deleteEdges_adj.mpr ⟨e,fun bad => ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact disjoint_left.mp h.dis ha ib
    exact disjoint_left.mp h.dis ha jb
  have ps : FourOn K S c := ⟨fun _ ha => p.bound _ (st ha),fun _ ha _ hb => ok _ ha _ (st hb)⟩
  let E := cutEdges K S (insert w B)
  have size : E.card = 4 := by
    unfold E
    rw [card_cutEdges]
    unfold crossing
    rw [sum_insert h.wb,← crossing,h.cut,q.two]
  have all : E.image (fun e => c e.1) = range 4 := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ k =>
      mem_range.mpr (ps.bound _ (mem_cutEdges.mp k).1)))
    rw [card_image_of_injOn (q.rain c ps),size,card_range]
  obtain ⟨⟨a,b⟩,ab,eq⟩ := mem_image.mp (all.ge (mem_range.mpr (p.bound w h.wt)))
  obtain ⟨ha,hb,e⟩ := mem_cutEdges.mp ab
  apply ok _ ha _ (insert_subset h.wt h.sub hb) e
  refine eq.trans ?_
  rcases mem_insert.mp hb with rfl | bb
  · rfl
  rcases (h.contact bb).mp ⟨a,mem_insert_of_mem ha,e⟩ with k | rfl | rfl
  · exact ((avoids h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt) ha bb e).2
      (mem_anchors.mp k).2).elim
  · exact wz
  exact wt

theorem apart (three : degIn K B w = 3)
    (l : Core K F B (insert z (anchors K B w)) U w)
    (r : Core K I B (insert t (anchors K B w)) R w)
    {i j} (ib : i ∈ B) (jb : j ∈ B) (io : i ∉ U ∨ j ∉ U) (jo : i ∉ R ∨ j ∉ R) :
    ¬ K.Adj i j := by
  intro ij
  obtain ⟨c,b,p⟩ := h.crit.edge i (h.sub ib) j (h.sub jb) ij
  have same {H : SimpleGraph V} {a X} (d : Core K H B (insert a (anchors K B w)) X w)
      (outside : i ∉ X ∨ j ∉ X) : c w = c a := by
    by_contra ne
    have sub := d.sub.trans (insert_subset h.wt h.sub)
    apply d.crit.bad
    refine ⟨c,fun _ k => b _ (sub k),?_⟩
    have edge {m n} (hm : m ∈ X) (hn : n ∈ X) (e : K.Adj m n) : c m ≠ c n := by
      apply p _ (sub hm) _ (sub hn)
      refine deleteEdges_adj.mpr ⟨e,fun bad => ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact outside.elim (· hm) (· hn)
      exact outside.elim (· hn) (· hm)
    have tip {m} (hm : m ∈ X) (k : m ∈ insert a (anchors K B w)) : c w ≠ c m := by
      rcases mem_insert.mp k with rfl | hit
      · exact ne
      exact edge d.mem hm (mem_anchors.mp hit).2
    intro m hm n hn e
    rcases d.le e with k | ⟨rfl,k,_⟩ | ⟨rfl,k,_⟩
    · exact edge hm hn k.2.2
    · exact tip hn k
    exact (tip hm k).symm
  exact h.changed three ib jb ⟨b,p⟩ (same l io) (same r jo)


theorem escape [DecidableRel F.Adj] (c : Core K F B D U w)
    {i j} (ib : i ∈ B) (iu : i ∈ U) (jb : j ∈ B) (jo : j ∉ U) (ij : K.Adj i j) :
    HighAt K T i ∧ degIn K (B \ U) i ≤ 1 := by
  have off : i ∉ D := by
    intro id
    have eq := eq_of_subset_of_card_le (c.bound ib)
      ((card_insert_le ..).trans ((Nat.succ_le_succ (c.forces.small _ id)).trans
        (c.crit.min_degree iu)))
    exact jo (mem_anchors.mp (eq.ge (mem_insert_of_mem (mem_anchors.mpr ⟨jb,ij⟩)))).1
  have sub : anchors F U i ∪ anchors K (B \ U) i ⊆ anchors K T i :=
    union_subset ((c.interior ib off).trans (filter_subset_filter _ h.sub))
      (filter_subset_filter _ (sdiff_subset.trans h.sub))
  have dis : Disjoint (anchors F U i) (anchors K (B \ U) i) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_anchors.mp b).1).2 (mem_anchors.mp a).1
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  have pos : 0 < (anchors K (B \ U) i).card :=
    card_pos.mpr ⟨j,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨jb,jo⟩,ij⟩⟩
  have lo := c.crit.min_degree iu
  have cap := h.cap _ (h.sub ib)
  refine ⟨⟨h.sub ib,?_⟩,?_⟩ <;> unfold degIn at * <;> omega

/-- A private region has at least three distinct high neighbours
in the common part, each sending just one edge into the region. -/
def Rim (K : SimpleGraph V) [DecidableRel K.Adj] (T B X : Finset V) :=
  (cutEdges K (B \ X) X).card ≥ 3 ∧
    ∀ i ∈ B \ X, ∀ j ∈ X, K.Adj i j → HighAt K T i ∧ degIn K X i ≤ 1

theorem rim [DecidableRel F.Adj] (c : Core K F B (insert z (anchors K B w)) U w)
    (tu : t ∉ U) : Rim K T B (B \ U) := by
  let X := B \ U
  have sub : X ⊆ B := sdiff_subset
  have dis := disjoint_insert_left.mpr ⟨h.wb,h.dis⟩
  have cov : T = (insert w S ∪ (B \ X)) ∪ X := by
    rw [union_assoc,sdiff_union_of_subset sub,h.all]
  have sep : Disjoint (insert w S ∪ (B \ X)) X :=
    disjoint_union_left.mpr ⟨dis.mono_right sub,sdiff_disjoint⟩
  have lo := h.crit.cut_lower cov sep ((insert_nonempty w S).mono subset_union_left)
    ⟨t,mem_sdiff.mpr ⟨(mem_cutEdges.mp h.vt).2.1,tu⟩⟩
  have edge : cutEdges K (insert w S ∪ (B \ X)) X ⊆ insert (v,t) (cutEdges K (B \ X) X) := by
    rintro ⟨i,j⟩ k
    obtain ⟨a,b,e⟩ := mem_cutEdges.mp k
    obtain ⟨jb,ju⟩ := mem_sdiff.mp b
    have out : j ∉ insert z (anchors K B w) := fun hit => ju (mem_anchors.mp (c.apex.ge hit)).1
    rcases mem_union.mp a with iw | ix
    · rcases mem_insert.mp iw with rfl | is'
      · exact (out (mem_insert_of_mem (mem_anchors.mpr ⟨jb,e⟩))).elim
      have eq := (mem_insert.mp (h.edges.ge (mem_cutEdges.mpr ⟨is',jb,e⟩))).resolve_left
        (fun e' => out (mem_insert.mpr (.inl (Prod.mk.inj e').2)))
      exact mem_insert.mpr (.inl (mem_singleton.mp eq))
    exact mem_insert_of_mem (mem_cutEdges.mpr ⟨ix,b,e⟩)
  have bound := (card_le_card edge).trans (card_insert_le ..)
  rw [card_cutEdges] at bound
  constructor
  · change 3 ≤ (cutEdges K (B \ X) X).card
    omega
  intro i hi j hj ij
  obtain ⟨ib,no⟩ := mem_sdiff.mp hi
  have iu := by_contra fun k => no (mem_sdiff.mpr ⟨ib,k⟩)
  exact h.escape c ib iu (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2 ij

theorem regions [Finite V] (three : degIn K B w = 3)
    (low : ∀ y ∈ B, (∃ i ∈ insert w S, K.Adj i y) → degIn K T y = 4) :
    ∃ X Y : Finset V, X ⊆ B ∧ Y ⊆ B ∧ z ∈ X ∧ t ∈ Y ∧ Disjoint X Y ∧
      (∀ i ∈ X, ∀ j ∈ Y, ¬ K.Adj i j) ∧ Disjoint (anchors K B w) (X ∪ Y) ∧
      Rim K T B X ∧ Rim K T B Y := by
  classical
  obtain ⟨U,F,l,tu⟩ := h.one_core three low
  obtain ⟨R,I,r,zr⟩ := h.reverse.one_core three low
  refine ⟨B \ R,B \ U,sdiff_subset,sdiff_subset,
    mem_sdiff.mpr ⟨(mem_cutEdges.mp h.uz).2.1,zr⟩,mem_sdiff.mpr ⟨(mem_cutEdges.mp h.vt).2.1,tu⟩,
    ?_,?_,?_,h.reverse.rim r zr,h.rim l tu⟩
  · apply Finset.disjoint_left.mpr
    intro i ir iu
    obtain ⟨ib,io⟩ := mem_sdiff.mp ir
    have no := (mem_sdiff.mp iu).2
    obtain ⟨j,k⟩ := card_pos.mp (show 0 < (anchors K T i).card from
      lt_of_lt_of_le (by decide : 0 < 4) (h.crit.min_degree (h.sub ib)))
    obtain ⟨jt,ij⟩ := mem_anchors.mp k
    rcases mem_union.mp (h.all.le jt) with a | jb
    · rcases (h.contact ib).mp ⟨j,a,ij.symm⟩ with hit | hit | hit
      · exact no (mem_anchors.mp (l.apex.ge (mem_insert_of_mem hit))).1
      · exact no (mem_anchors.mp (l.apex.ge (mem_insert.mpr (.inl hit)))).1
      exact io (mem_anchors.mp (r.apex.ge (mem_insert.mpr (.inl hit)))).1
    exact h.apart three l r ib jb (.inl no) (.inl io) ij
  · intro i hi j hj
    obtain ⟨ib,io⟩ := mem_sdiff.mp hi
    obtain ⟨jb,jo⟩ := mem_sdiff.mp hj
    exact h.apart three l r ib jb (.inr jo) (.inl io)
  apply Finset.disjoint_left.mpr
  intro i hit k
  rcases mem_union.mp k with ir | iu
  · exact (mem_sdiff.mp ir).2 (mem_anchors.mp (r.apex.ge (mem_insert_of_mem hit))).1
  exact (mem_sdiff.mp iu).2 (mem_anchors.mp (l.apex.ge (mem_insert_of_mem hit))).1

end Boundary
#print axioms Boundary.regions
end ThreeEdges.TwoExits
