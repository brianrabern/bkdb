import ForcedCore
import ForcedEdge

/-! # Put back one edge between two of three monochromatic ends -/
namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {K F : SimpleGraph V} [DecidableRel K.Adj]
    {S B U T : Finset V} {w u z v t a b : V}

structure Triple (K : SimpleGraph V) [DecidableRel K.Adj] (T S B : Finset V)
    (w u z v t : V) : Prop extends Boundary K T S B w u z v t where
  two : degIn K B w = 2
  diff : u ≠ v
  gap : ¬ CliqueOn K (insert u (anchors K S w))
  cl : HighClusters K T
  sp : SparseFours K T

structure PairCore (K F : SimpleGraph V) (S U : Finset V) (w u : V) : Prop where
  crit : CriticalOn F U
  sub : U ⊆ insert w S
  wu : F.Adj w u
  wu_mem : w ∈ U
  uu : u ∈ U
  edges : ∀ a ∈ U, ∀ b ∈ U, F.Adj a b → K.Adj a b ∨ (a = w ∧ b = u) ∨ (a = u ∧ b = w)

namespace Triple
variable (h : Triple K T S B w u z v t)
include h
theorem us : u ∈ S := (mem_cutEdges.mp h.uz).1
theorem vs : v ∈ S := (mem_cutEdges.mp h.vt).1
theorem st : insert w S ⊆ T := subset_union_left.trans h.all.ge
theorem side : Split K S B w := by
  rcases (rigid h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt)).2 with k | k
  · exact k
  have := h.two
  have := k.three
  omega

theorem equal {c : V → ℕ} (col : FourOn K (insert w S) c) : c w = c u ∧ c w = c v := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (anchors K B w).card by
    change 0 < degIn K B w; rw [h.two]; decide)
  have f := h.side.mono c col (w,b) (mem_cutEdges.mpr ⟨mem_insert_self ..,mem_anchors.mp hb⟩)
  exact ⟨f (u,z) (mem_cutEdges.mpr ⟨mem_insert_of_mem h.us,(mem_cutEdges.mp h.uz).2⟩),
    f (v,t) (mem_cutEdges.mpr ⟨mem_insert_of_mem h.vs,(mem_cutEdges.mp h.vt).2⟩)⟩

theorem colour : ColOn K (insert w S) 4 := by
  obtain ⟨c,k⟩ := h.crit.colour_shore h.all (disjoint_insert_left.mpr ⟨h.wb,h.dis⟩) h.right
  exact ⟨c,k.bound,k.valid⟩

theorem forced : ForcedPair K (insert w S) w u :=
  ⟨mem_insert_self ..,mem_insert_of_mem h.us,fun e => h.ws (e.symm ▸ h.us),fun _ k => (h.equal k).1⟩

theorem missing : ¬ K.Adj w u := (h.forced.missing h.colour).missing

theorem extract [Finite V] : ∃ U F, PairCore K F S U w u := by
  have m := h.forced.missing h.colour
  obtain ⟨U,sub,F,le,crit,_⟩ := exists_criticalOn (m.bad h.forced)
  have ed (a) (ha : a ∈ U) (b) (hb : b ∈ U) (e : F.Adj a b) :=
    ((m.adj _ (sub ha) _ (sub hb)).mp (le e)).imp_right Sym2.eq_iff.mp
  suffices ∃ a ∈ U, ∃ b ∈ U, F.Adj a b ∧ ¬ K.Adj a b by
    obtain ⟨a,ha,b,hb,e,no⟩ := this
    rcases (ed _ ha _ hb e).resolve_left no with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨U,F,crit,sub,e,ha,hb,ed⟩
    exact ⟨U,F,crit,sub,e.symm,hb,ha,ed⟩
  by_contra! no
  exact crit.bad (colOn_of_subgraph h.colour sub no)

end Triple

namespace PairCore
variable [DecidableRel F.Adj] (h : Triple K T S B w u z v t) (d : PairCore K F S U w u)
include d
omit [DecidableRel F.Adj] [DecidableRel K.Adj] in
theorem old {a b} (au : a ∈ U) (bu : b ∈ U) (aw : a ≠ w) (bw : b ≠ w)
    (e : F.Adj a b) : K.Adj a b :=
  (d.edges _ au _ bu e).resolve_right (fun k => k.elim (fun r => aw r.1) (fun r => bw r.2))

include h
theorem apex : anchors F U w = insert u (anchors K S w) := by
  apply eq_of_subset_of_card_le _ (le_trans _ (d.crit.min_degree d.wu_mem))
  · intro a ha
    obtain ⟨au,e⟩ := mem_anchors.mp ha
    rcases d.edges _ d.wu_mem _ au e with k | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact mem_insert_of_mem (mem_anchors.mpr ⟨(mem_insert.mp (d.sub au)).resolve_left e.ne.symm,k⟩)
    · exact mem_insert_self ..
    exact (e.ne rfl).elim
  exact (card_insert_le ..).trans (Nat.succ_le_succ h.side.three.le)

theorem low : w ∈ lowPart F 4 U := by
  have k := d.crit.min_degree d.wu_mem
  refine mem_filter.mpr ⟨d.wu_mem,le_antisymm ?_ k⟩
  change (anchors F U w).card ≤ 4
  rw [d.apex h]
  exact (card_insert_le ..).trans (Nat.succ_le_succ h.side.three.le)

theorem not_five : U.card ≠ 5 := by
  intro size
  apply h.gap
  intro i hi j hj ne
  obtain ⟨iu,wi⟩ := mem_anchors.mp ((d.apex h).ge hi)
  obtain ⟨ju,wj⟩ := mem_anchors.mp ((d.apex h).ge hj)
  exact d.old iu ju wi.ne.symm wj.ne.symm (d.crit.five_clique size i iu j ju ne)

/-- Charge wu to the original edge uz at u. Every other incidence
away from w keeps its original neighbour. -/
theorem account (au : a ∈ U) (aw : a ≠ w) :
    ∃ D ⊆ anchors K T a, D.card = degIn F U a ∧ D ⊆ insert z U ∧
      ∀ b ∈ D, b ≠ z → F.Adj a b := by
  let g b := if a = u ∧ b = w then z else b
  have zb := (mem_cutEdges.mp h.uz).2.1
  have zo : z ∉ U := fun k =>
    disjoint_left.mp (disjoint_insert_left.mpr ⟨h.wb,h.dis⟩) (d.sub k) zb
  have inj : Set.InjOn g ↑(anchors F U a) := by
    intro b hb c hc
    have bz : b ≠ z := by rintro rfl; exact zo (mem_anchors.mp hb).1
    have cz : c ≠ z := by rintro rfl; exact zo (mem_anchors.mp hc).1
    unfold g
    split_ifs <;> grind
  refine ⟨_,?_,card_image_of_injOn inj,?_,?_⟩
  · intro b k
    obtain ⟨i,hi,rfl⟩ := mem_image.mp k
    obtain ⟨iu,e⟩ := mem_anchors.mp hi
    unfold g
    split
    · next eq =>
        rw [eq.1]
        exact mem_anchors.mpr ⟨h.sub zb,(mem_cutEdges.mp h.uz).2.2⟩
    · next no =>
        exact mem_anchors.mpr ⟨h.st (d.sub iu),(d.edges _ au _ iu e).resolve_right
          (fun k => k.elim (fun r => aw r.1) no)⟩
  · intro b k
    obtain ⟨i,hi,rfl⟩ := mem_image.mp k
    unfold g
    split
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_anchors.mp hi).1
  intro b k ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp k
  unfold g at ne ⊢
  split at ne
  · exact (ne rfl).elim
  split
  · contradiction
  exact (mem_anchors.mp hi).2

theorem cap (a) (au : a ∈ U) : degIn F U a ≤ 5 := by
  by_cases k : a = w
  · subst a; exact (mem_filter.mp (d.low h)).2.le.trans (by decide)
  obtain ⟨D,sub,sz,_⟩ := d.account h au k
  exact sz.ge.trans ((card_le_card sub).trans (h.cap a (h.st (d.sub au))))

theorem high (ha : HighAt F U a) : a ∈ S ∧ HighAt K T a ∧
    ∀ b ∈ S, K.Adj a b → F.Adj a b := by
  have aw : a ≠ w := by
    rintro rfl
    have := ha.2
    have := (mem_filter.mp (d.low h)).2
    omega
  obtain ⟨D,sub,sz,_,back⟩ := d.account h ha.1 aw
  have same := eq_of_subset_of_card_le sub ((h.cap _ (h.st (d.sub ha.1))).trans (sz.trans ha.2).ge)
  exact ⟨(mem_insert.mp (d.sub ha.1)).resolve_left aw,
    ⟨h.st (d.sub ha.1),by rw [← ha.2,← sz,same]; rfl⟩,fun b bs e =>
    back _ (same.ge (mem_anchors.mpr ⟨h.st (mem_insert_of_mem bs),e⟩))
      (fun eq => disjoint_left.mp h.dis bs (eq.symm ▸ (mem_cutEdges.mp h.uz).2.1))⟩

end PairCore
end ThreeEdges.TwoExits
