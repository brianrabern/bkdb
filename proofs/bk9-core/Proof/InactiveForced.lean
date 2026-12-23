import InactiveCharge

/-! XII §2. Distinct contacts force an edge and a cut of size at least five. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b : V}

structure Pair (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) (q a b : V) : Prop
    extends Data G S P U T where
  tip : q ∈ U
  left : a ∈ S \ four T q
  right : b ∈ S \ four T q
  ne : a ≠ b
  hit : ∃ u ∈ T q, G.Adj a u
  meet : ∃ v ∈ T q, G.Adj b v

namespace Pair
variable (p : Pair G S P U T q a b)
include p

theorem forced : ForcedPair G (S \ four T q) a b := by
  refine ⟨p.left,p.right,p.ne,?_⟩
  intro c hc
  have d := degIn_union (G := G) (disjoint_sdiff (s := four T q) (t := S)) q
  rw [union_sdiff_of_subset (p.four_sub p.tip),p.label_degree p.tip (mem_insert_self ..),
    (mem_filter.mp (p.high p.tip)).2] at d
  let F := (anchors G (S \ four T q) q).image c
  have le : F.card ≤ degIn G (S \ four T q) q := card_image_le
  obtain ⟨t,ht,miss⟩ := exists_mem_notMem_of_card_lt_card (s := insert (c a) F) (t := range 4)
    (by rw [card_range]; have := card_insert_le (c a) F; omega)
  let f (v : V) := if v = q then t else c v
  have away (v) (hv : v ∈ S \ four T q) : v ≠ q :=
    fun eq => (mem_sdiff.mp hv).2 (mem_insert.mpr (.inl eq))
  have same (v) (hv : v ∈ S \ four T q) : f v = c v := ite_eq_right (away _ hv)
  have fq : f q = t := ite_eq_left rfl
  have diff (v) (hv : v ∈ S \ four T q) (e : G.Adj q v) : f q ≠ f v := by
    rw [fq,same _ hv]
    exact fun h => miss (mem_insert_of_mem (mem_image.mpr ⟨v,mem_anchors.mpr ⟨hv,e⟩,h.symm⟩))
  have split (v) (hv : v ∈ S \ T q) : v = q ∨ v ∈ S \ four T q := by
    simp only [four,mem_sdiff,mem_insert] at *
    tauto
  have col : FourOn G (S \ T q) f := by
    constructor
    · intro v hv
      rcases split _ hv with rfl | h
      · rw [fq]; exact mem_range.mp ht
      rw [same _ h]; exact hc.bound _ h
    intro u hu v hv e
    rcases split _ hu with rfl | i <;> rcases split _ hv with rfl | j
    · exact (e.ne rfl).elim
    · exact diff _ j e
    · exact (diff _ i e.symm).symm
    rw [same _ i,same _ j]
    exact hc.valid _ i _ j e
  obtain ⟨u,hu,ea⟩ := p.hit
  obtain ⟨v,hv,eb⟩ := p.meet
  have sub : S \ four T q ⊆ S \ T q := sdiff_subset_sdiff Subset.rfl (subset_insert ..)
  obtain ⟨w,hw,eq⟩ := p.critical.contact_colour (p.low _ p.tip) (p.triangle p.tip) col hu hv
    (mem_anchors.mpr ⟨sub p.left,ea.symm⟩)
  rw [same _ p.left] at eq
  obtain ⟨ws,e⟩ := mem_anchors.mp hw
  rcases split w ws with rfl | k
  · rw [fq] at eq
    exact (miss (mem_insert.mpr (.inl eq))).elim
  have wb := card_le_one.mp (p.outside p.tip hv).le w (mem_anchors.mpr ⟨k,e⟩)
    b (mem_anchors.mpr ⟨p.right,eb.symm⟩)
  rw [same _ k,wb] at eq
  exact eq.symm

theorem smaller : S \ four T q ⊂ S :=
  ssubset_of_subset_of_ne sdiff_subset (fun h =>
    (mem_sdiff.mp (show q ∈ S \ four T q from h.symm ▸ p.sub p.tip)).2 (mem_insert_self ..))

theorem extract [Finite V] :
    ∃ X ⊆ S \ four T q, ∃ H : SimpleGraph V, CriticalOn H X ∧ NewStar G H X a {b} := by
  classical
  have col := p.critical.colour_proper p.smaller
  have h := p.forced.missing col
  obtain ⟨X,xr,H,le,crit,_⟩ := exists_criticalOn (h.bad p.forced)
  have added : ∃ u ∈ X, ∃ v ∈ X, H.Adj u v ∧ ¬ G.Adj u v := by
    by_contra! no
    exact crit.bad (colOn_of_subgraph col xr no)
  have only (u) (hu : u ∈ X) (v) (hv : v ∈ X) (e : H.Adj u v) (no : ¬ G.Adj u v) :
      (u = a ∧ v = b) ∨ (u = b ∧ v = a) :=
    Sym2.eq_iff.mp (((h.adj _ (xr hu) _ (xr hv)).mp (le e)).resolve_left no)
  obtain ⟨u,hu,v,hv,e,no⟩ := added
  obtain ⟨hx,hy,edge⟩ : a ∈ X ∧ b ∈ X ∧ H.Adj a b := by
    rcases only u hu v hv e no with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hu,hv,e⟩
    · exact ⟨hv,hu,e.symm⟩
  refine ⟨X,xr,H,crit,hx,singleton_subset_iff.mpr hy,by simp [p.ne],?_⟩
  intro i hi j hj
  simp only [mem_singleton]
  constructor
  · rintro ⟨e',no'⟩
    exact (only i hi j hj e' no').imp_right And.symm
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨edge,h.missing⟩
    · exact ⟨edge.symm,fun k => h.missing k.symm⟩

end Pair

structure Project (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) (q a b : V)
    (H : SimpleGraph V) (X : Finset V) : Prop extends Pair G S P U T q a b where
  away : X ⊆ S \ four T q
  crit : CriticalOn H X
  fresh : NewStar G H X a {b}

namespace Project
variable (p : Project G S P U T q a b H X)
include p

theorem ax : a ∈ X := p.fresh.center
theorem bx : b ∈ X := singleton_subset_iff.mp p.fresh.sub
theorem xs : X ⊂ S := Finset.ssubset_of_subset_of_ssubset p.away p.smaller
theorem out : four T q ⊆ S \ X := fun _ h =>
  mem_sdiff.mpr ⟨p.four_sub p.tip h,fun k => (mem_sdiff.mp (p.away k)).2 h⟩
theorem new_edge {v w} (hv : v ∈ X) (hw : w ∈ X) (e : H.Adj v w) (no : ¬G.Adj v w) :
    (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  simpa only [mem_singleton,and_comm (a := w = a)] using (p.fresh.edges _ hv _ hw).mp ⟨e,no⟩
theorem cut_lower : 5 ≤ cut G S X := by
  rw [cut,crossing_comm]
  have low := p.critical.cut_sdiff p.xs p.crit.crit.nonempty
  by_contra! k
  have four' : crossing G X (S \ X) = 4 := by omega
  have cov := (union_sdiff_of_subset p.xs.1).symm
  obtain ⟨u,hu,ea⟩ := p.hit
  obtain ⟨v,hv,eb⟩ := p.meet
  have sub : T q ⊆ S \ X := (subset_insert ..).trans p.out
  have uv : u ≠ v := by
    rintro rfl
    exact p.ne (card_le_one.mp (p.outside p.tip hu).le a (mem_anchors.mpr ⟨p.left,ea.symm⟩)
      b (mem_anchors.mpr ⟨p.right,eb.symm⟩))
  rcases p.critical.four_cut cov four' disjoint_sdiff ⟨a,p.ax⟩ ⟨u,sub hu⟩ with ⟨mono,_⟩ | ⟨_,rain⟩
  · exact p.critical.cut_exclusion cov disjoint_sdiff four' mono sub (p.three _ p.tip)
      (p.low _ p.tip) (p.triangle p.tip) (p.out (mem_insert_self ..))
      (mem_filter.mp (p.high p.tip)).2 (fun _ => p.sees p.tip) hu hv uv
      ⟨a,p.ax,ea⟩ ⟨b,p.bx,eb⟩
  obtain ⟨c,hc,ok⟩ := p.critical.colour_proper p.xs
  have diff : c a ≠ c b := fun eq => p.ne (congrArg Prod.fst (rain c ⟨hc,ok⟩
    (show (a,u) ∈ cutEdges G X (S \ X) from mem_cutEdges.mpr ⟨p.ax,sub hu,ea⟩)
    (show (b,v) ∈ cutEdges G X (S \ X) from mem_cutEdges.mpr ⟨p.bx,sub hv,eb⟩) eq))
  refine p.crit.bad ⟨c,hc,?_⟩
  intro i hi j hj e
  by_cases old : G.Adj i j
  · exact ok _ hi _ hj old
  rcases p.new_edge hi hj e old with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact diff
  · exact diff.symm

end Project
end BK9.V3.Inactive
