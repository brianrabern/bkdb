import Six.Fork

/-! # Active paths cannot join the missing pairs at a disjoint split -/
open Finset
namespace BK9.Six.Trace
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R C T K L W E F : Finset V} {p i j y : V}
  (r : Trace G J R C p) (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
  (b : Trace G J R C i) (a : Trace G J R C j)
include d f r b

/-- At any later state where the pair has been kept, the twin
cannot have acquired another neighbour on the unrestricted side. -/
theorem exact_pair (o : OddCycleOn G C) (e : G.Adj p i)
    (opt : Opt G K L) (piece : Piece G L (C.erase p)) (pk : p ∈ K)
    (keep : anchors G b.D b.t ∩ r.S ⊆ K) :
    b.t ∈ K ∧ anchors G K b.t = insert p (anchors G b.D b.t ∩ r.S) := by
  obtain ⟨_,low,eq,_,_,_⟩ := r.split d f b o e
  have touch := touch_erase (b.ends o) p
  have hk : b.t ∈ K := by
    obtain ⟨q,hq,g⟩ := touch
    have all : b.t ∈ K ∪ L := opt.1.2.1.symm ▸ mem_univ _
    exact (mem_union.mp all).resolve_right fun l =>
      b.twin.1 (mem_erase.mp (piece.closed _ hq _ l g.symm)).2
  obtain ⟨_,_,z,_⟩ := r.atStart
  have ne : degIn G K b.t ≠ 4 := fun h =>
    z.protect d f opt piece touch ((b.twin.2.2 _ r.root).mpr e) ⟨hk,h⟩
  refine ⟨hk,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro w hw
    have j : w ∈ anchors G r.S b.t := eq.symm ▸ hw
    exact mem_anchors.mpr ⟨insert_subset pk keep hw,(mem_anchors.mp j).2⟩
  rw [← eq]
  change degIn G K b.t ≤ degIn G r.S b.t
  have := max_four d opt hk
  have := (low_mem.mp low).2
  omega

/-- On any active cycle away from the fixed path, the twin can
have a contact only if the active root itself is retained. -/
theorem contact (o : OddCycleOn G C) (e : G.Adj p i)
    (piece : Piece G L (C.erase p)) (pk : p ∈ K)
    (keep : anchors G b.D b.t ∩ r.S ⊆ K)
    (z : Active G K L y T) (away : Disjoint T (C.erase p))
    (hit : Touch G (insert y T) b.t) : y ∈ anchors G b.D b.t ∩ r.S := by
  obtain ⟨hk,pair⟩ := r.exact_pair d f b o e z.opt piece pk keep
  obtain ⟨_,low,eq,_,_,_⟩ := r.split d f b o e
  have three : degIn G K b.t = 3 := by
    change (anchors G K b.t).card = 3
    rw [pair,← eq]
    exact (low_mem.mp low).2
  obtain ⟨_,_,orig,_⟩ := r.atStart
  have yp : y ≠ p := by
    intro same
    subst y
    obtain ⟨w,hw,g⟩ := orig.touches d
    exact disjoint_left.mp away (z.sees (piece.sub hw) g) hw
  have by' : G.Adj b.t y := by
    by_contra miss
    obtain ⟨q,hq,g⟩ := hit
    have pos := (mem_insert.mp hq).resolve_left (fun l => miss (l ▸ g))
    have ne : b.t ≠ y := by
      intro eq'
      rw [eq',z.high.2] at three
      contradiction
    have h := new_degree (t := b.t) z pos
    simp only [miss,g,↓reduceIte] at h
    exact orig.protect d f (z.rotate d f pos).opt (z.stays piece away pos)
      (touch_erase (b.ends o) p) ((b.twin.2.2 _ r.root).mpr e)
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,hk⟩),by omega⟩
  have m : y ∈ anchors G K b.t := mem_anchors.mpr ⟨z.high.1,by'⟩
  rw [pair] at m
  exact (mem_insert.mp m).resolve_left yp

include a in
/-- No single active path, including the fixed path if active,
can contain a missing neighbour from each side of a disjoint split. -/
theorem separate (o : OddCycleOn G C) (e : G.Adj p i) (g : G.Adj p j)
    (dis : Disjoint (anchors G b.D b.t ∩ r.S) (anchors G a.D a.t ∩ r.S))
    (z : Active G r.I r.L y T) :
    Disjoint T (anchors G b.D b.t \ r.S) ∨ Disjoint T (anchors G a.D a.t \ r.S) := by
  obtain ⟨_,s,_,l,_⟩ := r.before
  have pk := s (low_mem.mp l).1
  by_cases away : Disjoint T (C.erase p)
  · by_contra! no
    obtain ⟨w,wt,wb⟩ := not_disjoint_iff.mp no.1
    obtain ⟨v,vt,va⟩ := not_disjoint_iff.mp no.2
    exact disjoint_left.mp dis
      (r.contact d f b o e r.piece pk (inter_subset_right.trans s) z away
        ⟨w,mem_insert_of_mem wt,(mem_anchors.mp (mem_sdiff.mp wb).1).2⟩)
      (r.contact d f a o g r.piece pk (inter_subset_right.trans s) z away
        ⟨v,mem_insert_of_mem vt,(mem_anchors.mp (mem_sdiff.mp va).1).2⟩)
  obtain ⟨w,wt,wc⟩ := not_disjoint_iff.mp away
  have eq := z.piece.eq r.piece wt wc
  left
  rw [eq]
  exact disjoint_left.mpr fun v hv h =>
    (b.external d (mem_anchors.mp (mem_sdiff.mp h).1).2).mp
      (mem_anchors.mp (mem_sdiff.mp h).1).1 (mem_erase.mp hv).2

include a in
/-- If W touches both twins and is ever broken up, a retained
vertex must depart in a strictly earlier exchange. The two pairs
are still intact before that exchange, and W survives it whole. -/
theorem critical_departure (o : OddCycleOn G C) (e : G.Adj p i) (g : G.Adj p j)
    (dis : Disjoint (anchors G b.D b.t ∩ r.S) (anchors G a.D a.t ∩ r.S))
    (bw : Touch G W b.t) (aw : Touch G W a.t)
    (start : Piece G r.L W) (run : Run G (C.erase p) r.I r.L E F)
    (broken : ¬ Piece G F W) :
    let U := (anchors G b.D b.t ∩ r.S) ∪ (anchors G a.D a.t ∩ r.S)
    ∃ K L y T q, Run G (C.erase p) r.I r.L K L ∧ U ⊆ K ∧ y ∈ U ∧
      (∃ S ⊆ K, Crit G 3 S ∧ High G S y ∧ p ∈ S) ∧
      Active G K L y T ∧ ¬ Touch G (C.erase p) y ∧ q ∈ T ∧ Disjoint T W ∧ Piece G L W ∧
      Piece G (turn L y q) W ∧ Run G (C.erase p) (enter K y q) (turn L y q) E F := by
  intro U
  obtain ⟨_,s,_,l,_⟩ := r.before
  have aux : ∀ M N, Run G (C.erase p) M N E F → p ∈ M → U ⊆ M →
      Piece G N (C.erase p) → Piece G N W →
      ∃ K L y T q, Run G (C.erase p) M N K L ∧ U ⊆ K ∧ y ∈ U ∧
        (∃ S ⊆ K, Crit G 3 S ∧ High G S y ∧ p ∈ S) ∧
        Active G K L y T ∧ ¬ Touch G (C.erase p) y ∧ q ∈ T ∧ Disjoint T W ∧ Piece G L W ∧
        Piece G (turn L y q) W ∧ Run G (C.erase p) (enter K y q) (turn L y q) E F := by
    intro M N seq
    clear run
    induction seq with
    | stop => exact fun _ _ _ w => (broken w).elim
    | @step M N E F S T y q sub cr hi z n pos rest ih =>
      intro pm hold piece w
      have away := z.away d ⟨piece.sub,piece.closed⟩ n
      have far : Disjoint T W := by
        by_contra no
        obtain ⟨v,vt,vw⟩ := not_disjoint_iff.mp no
        have eq := z.piece.eq w vt vw
        have subW : W ⊆ insert y T := by rw [eq]; exact subset_insert ..
        obtain ⟨u,uw,bu⟩ := bw
        obtain ⟨t,tw,at'⟩ := aw
        exact disjoint_left.mp dis
          (r.contact d f b o e piece pm (subset_union_left.trans hold) z away ⟨u,subW uw,bu⟩)
          (r.contact d f a o g piece pm (subset_union_right.trans hold) z away ⟨t,subW tw,at'⟩)
      have next := z.stays w far pos
      by_cases hit : y ∈ U
      · have force : ∀ {i} (b : Trace G J R C i), G.Adj p i →
            anchors G b.D b.t ∩ r.S ⊆ M → y ∈ anchors G b.D b.t ∩ r.S → p ∈ S := by
          intro i k pi keep hy
          obtain ⟨km,eq⟩ := r.exact_pair d f k o pi z.opt piece pm keep
          have ks := critical_neighbour d z.opt sub hi km (mem_anchors.mp (mem_inter.mp hy).1).2.symm
          obtain ⟨_,low,old,_,_,_⟩ := r.split d f k o pi
          have all : anchors G M k.t = anchors G S k.t := by
            symm
            refine eq_of_subset_of_card_le (filter_subset_filter _ sub) ?_
            rw [eq,← old]
            exact (low_mem.mp low).2.le.trans (cr.le_degIn ks)
          have pk : p ∈ anchors G M k.t := by rw [eq]; simp
          exact (mem_anchors.mp (all ▸ pk : p ∈ anchors G S k.t)).1
        have ps := (mem_union.mp hit).elim (force b e (subset_union_left.trans hold))
          (force a g (subset_union_right.trans hold))
        exact ⟨M,N,y,T,q,.stop,hold,hit,⟨S,sub,cr,hi,ps⟩,z,n,pos,far,w,next,rest⟩
      have py : p ≠ y := by
        obtain ⟨_,_,orig,_⟩ := r.atStart
        obtain ⟨t,ht,h⟩ := orig.touches d
        exact fun k => n ⟨t,ht,k ▸ h⟩
      have keep : U ⊆ enter M y q := fun t ht =>
        mem_insert_of_mem (mem_erase.mpr ⟨fun k => hit (k ▸ ht),hold ht⟩)
      obtain ⟨K,L,u,D,t,pre,data⟩ := ih broken (mem_insert_of_mem (mem_erase.mpr ⟨py,pm⟩))
        keep (z.stays piece away pos) next
      exact ⟨K,L,u,D,t,.step sub cr hi z n pos pre,data⟩
  exact aux _ _ run (s (low_mem.mp l).1)
    (union_subset (inter_subset_right.trans s) (inter_subset_right.trans s)) r.piece start

include a in
/-- If W touches both twins and is ever broken up, a retained
vertex must depart in a strictly earlier exchange. The two pairs
are still intact before that exchange, and W survives it whole. -/
theorem first_departure (o : OddCycleOn G C) (e : G.Adj p i) (g : G.Adj p j)
    (dis : Disjoint (anchors G b.D b.t ∩ r.S) (anchors G a.D a.t ∩ r.S))
    (bw : Touch G W b.t) (aw : Touch G W a.t)
    (start : Piece G r.L W) (run : Run G (C.erase p) r.I r.L E F)
    (broken : ¬ Piece G F W) :
    let U := (anchors G b.D b.t ∩ r.S) ∪ (anchors G a.D a.t ∩ r.S)
    ∃ K L y T q, Run G (C.erase p) r.I r.L K L ∧ U ⊆ K ∧ y ∈ U ∧
      Active G K L y T ∧ ¬ Touch G (C.erase p) y ∧ q ∈ T ∧ Disjoint T W ∧ Piece G L W ∧
      Piece G (turn L y q) W ∧ Run G (C.erase p) (enter K y q) (turn L y q) E F := by
  obtain ⟨K,L,y,T,q,pre,keep,hy,_,z,h⟩ :=
    r.critical_departure d f b a o e g dis bw aw start run broken
  exact ⟨K,L,y,T,q,pre,keep,hy,z,h⟩

include a in
/-- A component meeting both twins can contribute to the final
critical subset only if a saturated retained vertex misses both
the entire component and the original cycle. -/
theorem final_contact (o : OddCycleOn G C) (e : G.Adj p i) (g : G.Adj p j)
    (dis : Disjoint (anchors G b.D b.t ∩ r.S) (anchors G a.D a.t ∩ r.S))
    (bw : Touch G W b.t) (aw : Touch G W a.t) (start : Piece G r.L W)
    (meet : ¬ Disjoint W r.D) :
    ∃ y ∈ (anchors G b.D b.t ∩ r.S) ∪ (anchors G a.D a.t ∩ r.S),
      G.degree y = 6 ∧ ¬ Touch G C y ∧ ¬ Touch G W y := by
  obtain ⟨w,hw,wd⟩ := not_disjoint_iff.mp meet
  have broken : ¬ Piece G r.B W :=
    fun h => disjoint_left.mp r.active.opt.1.1 (r.sub wd) (h.sub hw)
  obtain ⟨K,L,y,T,_,_,_,hy,z,n,_,far,wl,_⟩ :=
    r.first_departure d f b a o e g dis bw aw start r.last broken
  refine ⟨y,hy,z.ring.sat _ z.ring.root,?_,?_⟩
  · rintro ⟨v,hv,h⟩
    by_cases m : v = p
    · subst v
      rcases mem_union.mp hy with l|l
      · exact no_common f ((b.twin.2.2 p r.root).mpr e) h
          (mem_anchors.mp (mem_inter.mp l).1).2.symm
      exact no_common f ((a.twin.2.2 p r.root).mpr g) h
        (mem_anchors.mp (mem_inter.mp l).1).2.symm
    exact n ⟨v,mem_erase.mpr ⟨m,hv⟩,h⟩
  rintro ⟨v,hv,h⟩
  exact disjoint_left.mp far (z.sees (wl.sub hv) h) hv

end BK9.Six.Trace
