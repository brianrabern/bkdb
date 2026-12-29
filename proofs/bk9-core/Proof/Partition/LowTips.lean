import Partition.SparseTips
import FourCut
import K6Free.Colouring
import PairDegrees

/-! # A bridge cannot survive deletion of two independent lows

Place each low on the shore where it has more neighbours. If neither
splits evenly, the resulting cut has size at most three. For an evenly
split low, its four neighbours must be rainbow in every colouring off
that low. Two different colour swaps across the bridge contradict this.
-/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {H W C S A B : Finset V} {a b : V}

omit [Fintype V] in
section

private theorem low_rainbow (h : CriticalOn J W) (ha : a ∈ W) (da : degIn J W a = 4)
    {c : V → ℕ} (hc : FourOn J (W.erase a) c)
    {x y} (hx : x ∈ W.erase a) (hy : y ∈ W.erase a)
    (ax : J.Adj a x) (ay : J.Adj a y) (eq : c x = c y) : x = y := by
  have cov : W = W.erase a ∪ {a} := by rw [union_singleton,insert_erase ha]
  have cut : crossing J (W.erase a) {a} = 4 := by
    have t := K6Free.degIn_insert_of_notMem (G := J) (x := a) (notMem_erase a W)
    rw [insert_erase ha] at t
    simpa [crossing,da] using t.symm.trans da
  have mono : MonoEnds J {a} (W.erase a) := by
    intro d _ i hi k hk
    rw [mem_singleton.mp (mem_cutEdges.mp hi).1,mem_singleton.mp (mem_cutEdges.mp hk).1]
  have rain := h.rainbow_of_mono cov cut (by simp) ⟨x,hx⟩ mono
  exact congrArg Prod.fst (rain c hc
    (show (x,a) ∈ cutEdges J (W.erase a) {a} from mem_cutEdges.mpr ⟨hx,by simp,ax.symm⟩)
    (show (y,a) ∈ cutEdges J (W.erase a) {a} from mem_cutEdges.mpr ⟨hy,by simp,ay.symm⟩) eq)

private theorem even_side (h : CriticalOn J W) (ha : a ∈ W) (da : degIn J W a = 4)
    (cov : W.erase a = insert b (A ∪ B)) (dis : Disjoint A B)
    (left : 2 ≤ degIn J A a) (right : 2 ≤ degIn J B a)
    (small : crossing J A B ≤ 1) : False := by
  obtain ⟨c,bound,proper⟩ := h.vertex a ha
  have hc : FourOn J (W.erase a) c := ⟨bound,proper⟩
  have sub : A ∪ B ⊆ W.erase a := (subset_insert ..).trans cov.ge
  have l : A ⊆ W.erase a := subset_union_left.trans sub
  have r : B ⊆ W.erase a := subset_union_right.trans sub
  have inc {u} (hu : u ∈ W.erase a) (out : u ∉ A) : u = b ∨ u ∈ B :=
    (mem_insert.mp (cov.le hu)).imp_right fun i => (mem_union.mp i).resolve_left out
  have force {u v} (ua : u ∈ anchors J A a) (vb : v ∈ anchors J B a)
      (ub : c u ≠ c b) (vb' : c v ≠ c b) :
      ∃ e ∈ cutEdges J A B, Equiv.swap (c u) (c v) (c e.1) = c e.2 := by
    obtain ⟨ui,au⟩ := mem_anchors.mp ua
    obtain ⟨vi,av⟩ := mem_anchors.mp vb
    by_contra! safe
    let f := Equiv.swap (c u) (c v) ∘ c
    have hf : FourOn J (W.erase a) f := hc.recolour (bound _ (l ui)) (bound _ (r vi))
    have cross (i) (ia : i ∈ A) (k) (kw : k ∈ W.erase a) (ka : k ∉ A)
        (e : J.Adj i k) : f i ≠ c k := by
      rcases inc kw ka with rfl | kb
      · have fb : f k = c k := Equiv.swap_apply_of_ne_of_ne ub.symm vb'.symm
        exact (hf.valid _ (l ia) _ kw e).trans_eq fb
      exact safe (i,k) (mem_cutEdges.mpr ⟨ia,kb,e⟩)
    let g i := if i ∈ A then f i else c i
    have hg : FourOn J (W.erase a) g := by
      unfold g
      constructor
      · intro i hi
        split
        · exact hf.bound _ hi
        exact bound _ hi
      intro i hi k hk e
      split_ifs with ia ka ka
      · exact hf.valid _ hi _ hk e
      · exact cross i ia k hk ka e
      · exact (cross k ka i hi ia e.symm).symm
      exact proper _ hi _ hk e
    have va := disjoint_right.mp dis vi
    exact va ((low_rainbow h ha da hg (l ui) (r vi) au av (by simp [g,ui,va,f])) ▸ ui)
  have unique {u v i k} (ua : u ∈ anchors J A a) (vb : v ∈ anchors J B a)
      (ia : i ∈ anchors J A a) (kb : k ∈ anchors J B a)
      (ub : c u ≠ c b) (vv : c v ≠ c b) (ib : c i ≠ c b) (kk : c k ≠ c b) :
      c u = c i ∧ c v = c k := by
    obtain ⟨e,he,fe⟩ := force ua vb ub vv
    obtain ⟨d,hd,fd⟩ := force ia kb ib kk
    obtain rfl : e = d := card_le_one.mp ((card_cutEdges ..).le.trans small) e he d hd
    obtain ⟨ea,eb,adj⟩ := mem_cutEdges.mp he
    have ne := proper _ (l ea) _ (r eb) adj
    have diff : c u ≠ c k := by
      obtain ⟨hu,au⟩ := mem_anchors.mp ua
      obtain ⟨hk,ak⟩ := mem_anchors.mp kb
      exact fun eq => disjoint_right.mp dis hk ((low_rainbow h ha da hc (l hu) (r hk) au ak eq) ▸ hu)
    simp only [Equiv.swap_apply_def] at fe fd
    split_ifs at fe fd <;> grind
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp left
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp right
  have ll : c i ≠ c j := fun e => ij (low_rainbow h ha da hc
    (l (mem_anchors.mp hi).1) (l (mem_anchors.mp hj).1) (mem_anchors.mp hi).2 (mem_anchors.mp hj).2 e)
  have rr : c u ≠ c v := fun e => uv (low_rainbow h ha da hc
    (r (mem_anchors.mp hu).1) (r (mem_anchors.mp hv).1) (mem_anchors.mp hu).2 (mem_anchors.mp hv).2 e)
  have avoid {x y} (hx : x ∈ anchors J A a) (hy : y ∈ anchors J B a) : c x ≠ c y := by
    obtain ⟨xa,ax⟩ := mem_anchors.mp hx
    obtain ⟨yb,ay⟩ := mem_anchors.mp hy
    exact fun e => disjoint_right.mp dis yb ((low_rainbow h ha da hc (l xa) (r yb) ax ay e) ▸ xa)
  by_cases ib : c i = c b
  · have jb := ll.symm.trans_eq ib
    exact rr (unique hj hu hj hv jb ((avoid hi hu).symm.trans_eq ib) jb ((avoid hi hv).symm.trans_eq ib)).2
  by_cases jb : c j = c b
  · exact rr (unique hi hu hi hv ib ((avoid hj hu).symm.trans_eq jb) ib ((avoid hj hv).symm.trans_eq jb)).2
  by_cases ub : c u = c b
  · exact ll (unique hi hv hj hv ib (rr.symm.trans_eq ub) jb (rr.symm.trans_eq ub)).1
  exact ll (unique hi hu hj hu ib ub jb ub).1

private theorem cross_add {x : V} (out : x ∉ A) :
    crossing J (insert x A) B = degIn J B x + crossing J A B := by
  rw [crossing_comm, crossing_comm J A B]
  exact sum_insert out

/-- Deleting two independent lows from a 5-critical graph leaves every
nontrivial cut with at least two edges. No degree cap elsewhere is needed. -/
theorem two_low_cut (h : CriticalOn J W) (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b)
    (miss : ¬ J.Adj a b) (da : degIn J W a = 4) (db : degIn J W b = 4)
    (cov : W \ {a,b} = A ∪ B) (dis : Disjoint A B) (l : A.Nonempty) (r : B.Nonempty) :
    2 ≤ crossing J A B := by
  by_contra! small
  have out : a ∉ A ∪ B := cov ▸ by simp
  have out' : b ∉ A ∪ B := cov ▸ by simp
  rw [mem_union,not_or] at out out'
  have ax := out.1
  have ay := out.2
  have bx := out'.1
  have by' := out'.2
  have ea : W.erase a = insert b (A ∪ B) := by
    rw [← cov,pair_comm a b,sdiff_insert,sdiff_singleton_eq_erase,
      insert_erase (mem_erase.mpr ⟨diff.symm,hb⟩)]
  have eb : W.erase b = insert a (A ∪ B) := by
    rw [← cov,sdiff_insert,sdiff_singleton_eq_erase,insert_erase (mem_erase.mpr ⟨diff,ha⟩)]
  have full : W = insert a (insert b (A ∪ B)) := by rw [← ea,insert_erase ha]
  have sep : Disjoint ({a,b} : Finset V) (A ∪ B) := by
    simp [disjoint_insert_left,ax,ay,bx,by']
  have parts (x) : degIn J W x = degIn J {a,b} x + degIn J A x + degIn J B x := by
    rw [add_assoc, ← degIn_union dis, ← degIn_union sep]
    simp only [insert_union,singleton_union,← full]
  have la := parts a
  have lb := parts b
  have rev : ¬ J.Adj b a := fun e => miss e.symm
  have za : degIn J {a,b} a = 0 := by simp [degIn,anchors,filter_insert,filter_singleton,miss]
  have zb : degIn J {a,b} b = 0 := by simp [degIn,anchors,filter_insert,filter_singleton,rev]
  have ab : a ∉ insert b A := by simp [diff,ax]
  have ab' : a ∉ insert b B := by simp [diff,ay]
  have cut₁ := h.cut_lower (show W = insert a (insert b A) ∪ B by rw [insert_union,insert_union,full])
    (by simp [disjoint_insert_left,ay,by',dis]) (insert_nonempty ..) r
  have cut₂ := h.cut_lower (show W = insert a (insert b B) ∪ A by
    rw [insert_union,insert_union,union_comm B A,full])
    (by simp [disjoint_insert_left,ax,bx,dis.symm]) (insert_nonempty ..) l
  have cut₃ := h.cut_lower (show W = insert a A ∪ insert b B by
    rw [insert_union,union_insert,full]) (by simp [disjoint_insert_left,disjoint_insert_right,diff.symm,ay,bx,dis])
    (insert_nonempty ..) (insert_nonempty ..)
  have cut₄ := h.cut_lower (show W = insert a B ∪ insert b A by
    rw [insert_union,union_insert,union_comm B A,full])
    (by simp [disjoint_insert_left,disjoint_insert_right,diff.symm,ax,by',dis.symm])
    (insert_nonempty ..) (insert_nonempty ..)
  rw [cross_add ab,cross_add bx] at cut₁
  rw [cross_add ab',cross_add by',crossing_comm J B A] at cut₂
  rw [cross_add ax,crossing_comm J A,cross_add by',crossing_comm J B A,
    K6Free.degIn_insert_of_notMem by',ite_eq_right miss] at cut₃
  rw [cross_add ay,crossing_comm J B,cross_add bx,K6Free.degIn_insert_of_notMem bx,ite_eq_right miss] at cut₄
  by_cases bal : degIn J A a = 2
  · exact even_side h ha da ea dis bal.ge (by omega) (by omega)
  exact even_side h hb db eb dis (by omega) (by omega) (by omega)

end

omit [Fintype V] in
theorem Witness.low_tips (w : Witness G H J W) (free : Free G H)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b) (miss : ¬ G.Adj a b)
    (da : degIn J W a = 4) (db : degIn J W b = 4) (tree : Tree G C) :
    ¬ W \ {a,b} ⊆ C := by
  intro sub
  have pair : ({a,b} : Finset V) ⊆ W := insert_subset ha (singleton_subset_iff.mpr hb)
  have size : 4 ≤ (W \ {a,b}).card := by
    rw [card_sdiff_of_subset pair,card_pair diff]
    have := w.large free
    omega
  have join : ∀ u, degIn G (W \ {a,b}) u + degIn G {a,b} u = degIn G W u := by
    intro u
    rw [← degIn_union sdiff_disjoint, sdiff_union_of_subset pair]
  have four : G.IsNClique 4 (W \ {a,b}) := by
    induction tree with
    | node f =>
      rw [eq_of_subset_of_card_le sub (f.card_eq.le.trans size)]
      exact f
    | @join L R p q _ _ edge ih jh =>
      by_cases l : W \ {a,b} ⊆ L
      · exact ih l
      by_cases r : W \ {a,b} ⊆ R
      · exact jh r
      let D := W \ {a,b}
      obtain ⟨u,hu,nu⟩ := not_subset.mp l
      obtain ⟨v,hv,nv⟩ := not_subset.mp r
      have cov : D = D ∩ L ∪ D ∩ R := by rw [← inter_union_distrib_left,inter_eq_left.mpr sub]
      have many := two_low_cut w.critical ha hb diff (fun e => miss (w.edges e)) da db cov
        (edge.disj.mono inter_subset_right inter_subset_right)
        ⟨v,mem_inter.mpr ⟨hv,(mem_union.mp (sub hv)).resolve_right nv⟩⟩
        ⟨u,mem_inter.mpr ⟨hu,(mem_union.mp (sub hu)).resolve_left nu⟩⟩
      rw [← card_cutEdges] at many
      have one : cutEdges J (D ∩ L) (D ∩ R) ⊆ {(p,q)} := by
        rintro ⟨i,k⟩ e
        obtain ⟨il,kr,ik⟩ := mem_cutEdges.mp e
        exact mem_singleton.mpr (Prod.ext_iff.mpr
          (edge.only _ (mem_inter.mp il).2 _ (mem_inter.mp kr).2 (w.edges ik)))
      exact absurd (many.trans (card_le_card one)) (by simp)
  have none : degIn G {a,b} a = 0 := by simp [degIn,anchors,filter_insert,filter_singleton,miss]
  have hi := w.lower ha
  have := join a
  have full : W \ {a,b} = anchors G (W \ {a,b}) a :=
    (eq_of_subset_of_card_le (filter_subset _ _) (show (W \ {a,b}).card ≤ degIn G (W \ {a,b}) a by
      rw [four.card_eq]; omega)).symm
  apply free _ (insert_subset (w.sub ha) (sdiff_subset.trans w.sub))
  exact four.insert fun _ hv => (mem_anchors.mp (full ▸ hv)).2

omit [Fintype V] [DecidableRel G.Adj] in
theorem Witness.tips_connected (w : Witness G H J W)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b)
    (ca : degIn J W a ≤ 5) (cb : degIn J W b ≤ 5)
    (low : degIn J W a + degIn J W b ≤ 9) :
    ConnOn J (W \ {a,b}) := by
  rw [sdiff_insert,sdiff_singleton_eq_erase]
  by_contra bad
  obtain ⟨_,eq,eq'⟩ := w.critical.separator_high hb ha diff.symm bad cb ca
  omega


end BK9.V3.Partition
