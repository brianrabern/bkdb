import DisjointSix.Splits

/-! ## Reverse.Unique -/

section
/-! The exchange theorem for one six-clique. A marked clique has all moves
or at least two essential moves. An unmarked clique has at least three
essential removable members, including the present omission. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J Q : Finset V} {X Y Z : Finset (Finset V)} {y r : V}

omit [DecidableRel G.Adj] in
theorem full_swap (s : MaxSplit G (J.erase y)) (hy : y ∈ J)
    (hy' : y ∈ removable G (J.erase y)ᶜ 3) :
    ∀ r ∈ removable G J 5, MaxSplit G (J.erase r) := by
  intro z hz
  have t := s.exchange hy' (z := z) (by rwa [insert_erase hy])
  rwa [insert_erase hy] at t

theorem Best.charge (g : Minimum G) (m : Best G (J.erase y) X)
    (h : y ∈ removable G (J.erase y)ᶜ 3)
    (d : degIn G J y = 6) : degIn G (J.erase y)ᶜ y = 3 := by
  have := (m.split.1.feasible h).degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self,degIn_erase_self] at this
  have := m.split.1.degree g h
  omega

namespace Whole

omit [Fintype V] in
theorem missing_marks (a : Whole G J Q) (b : Inner G J X) (p : Marks G J Y)
    (hr : r ∈ essential G J Q X) :
    degIn G J r = 6 ∧ degIn G (cut Y) r = 0 := by
  obtain ⟨rq,t⟩ := mem_essential.mp hr
  have he := degIn_mono (G := G) (keep_anti (J \ Q) (p.le b.toPeak)) r
  have cap := a.cap rq
  have hsub := (a.at_full.mp p.nodes).sub
  have e := degIn_union (G := G) (disjoint_sdiff (s := cut Y) (t := J \ Q)) r
  rw [union_sdiff_of_subset hsub] at e
  have f := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := J)) r
  rw [union_sdiff_of_subset a.sub] at f
  have := clique_deg a.six rq
  unfold keep at *
  omega

/-- Specialise A-089 to a unique six-clique. The two alternatives
distinguish a changing mark from a family of ordinary moves. -/
theorem moves (a : Whole G J Q) (m : Best G (J.erase y) Y) (g : Minimum G)
    (hy : y ∈ Q) (h : y ∈ removable G (J.erase y)ᶜ 3) :
    (∃ Z, Nodes G (J \ Q) Z ∧ Y = insert (Q.erase y) Z ∧
      ∃ E ⊆ Q, y ∈ E ∧ 2 ≤ E.card ∧ (E = Q ∨ ∀ v ∈ E, degIn G J v = 6) ∧
      ∀ v ∈ E, Best G (J.erase v) (insert (Q.erase v) Z)) ∨
    (Q.erase y ∉ Y ∧ ∃ E ⊆ Q, y ∈ E ∧ 3 ≤ E.card ∧
      ∀ v ∈ E, Best G (J.erase v) Y ∧ degIn G J v = 6 ∧ degIn G (cut Y) v = 0) := by
  obtain ⟨Z,o⟩ := marks_exists G (J \ Q)
  obtain ⟨X,b⟩ := inner_exists G J
  obtain ⟨W,p⟩ := marks_exists G J
  have swap := full_swap m.split (a.sub hy) h
  have hn := m.split.1.not_five g h
  rw [insert_erase (a.sub hy)] at hn
  have hrem := mem_removable.mpr ⟨a.sub hy,m.split.1.1⟩
  by_cases le : score G J X ≤ score G (J \ Q) Z + 34
  · left
    have hall := a.all_omit o b.toPeak (by omega)
    have alt : score G J X < score G (J \ Q) Z + 34 ∨ y ∈ essential G J Q X :=
      le.lt_or_eq.imp_right fun eq => a.force_tie o b hy eq m swap
    have he := m.marks.eq (a.drop o b hy le alt)
    have change : ∀ v ∈ Q, (score G J X < score G (J \ Q) Z + 34 ∨
        v ∈ essential G J Q X) → Best G (J.erase v) (insert (Q.erase v) Z) := by
      intro v hv hv'
      refine m.change (swap _ (hall hv)) (a.drop o b hv le hv') ?_ ?_
      · rw [he,a.deleteScore hv o.nodes,a.deleteScore hy o.nodes]
      · rw [he,deleted _ _ _ _ hv,deleted _ _ _ _ hy]
    refine ⟨Z,o.nodes,he,?_⟩
    rcases le.lt_or_eq with lt|eq
    · exact ⟨Q,Subset.rfl,hy,by rw [a.six.card_eq]; decide,Or.inl rfl,
        fun v hv => change v hv (.inl lt)⟩
    have := a.essential_count o.toPeak (a.at_full.mp b.nodes)
    exact ⟨essential G J Q X,filter_subset ..,alt.resolve_left (by omega),by omega,
      Or.inr (fun _ hv => (a.missing_marks b p hv).1),
      fun _ hv => change _ (mem_essential.mp hv).1 (.inr hv)⟩
  · right
    have gt := not_le.mp le
    have ey := a.force_heavy o b p gt hy hn hrem m swap
    have he := m.marks.eq (a.retain o b p gt ey)
    subst Y
    refine ⟨a.fresh hy (a.at_full.mp p.nodes),essential G J Q X ∩ removable G J 5,
      inter_subset_left.trans (filter_subset ..),mem_inter.mpr ⟨ey,hrem⟩,
      a.many o b.toPeak hn hrem gt,?_⟩
    intro v hv
    obtain ⟨ess,rem⟩ := mem_inter.mp hv
    have vq := (mem_essential.mp ess).1
    have n := a.retain o b p gt ess
    refine ⟨m.change (swap _ rem) n ?_ ?_,a.missing_marks b p ess⟩
    · have := a.essential_on_peak b ess p.toPeak
      have := a.essential_on_peak b ey p.toPeak
      omega
    · have e := n.nodes.size
      have f := m.marks.nodes.size
      rw [card_erase_of_mem (a.sub vq)] at e
      rw [card_erase_of_mem (a.sub hy)] at f
      omega

end Whole
end BK9.Reverse

end

/-! ## Reverse.Kernel -/

section
/-! Smallest induced obstruction that lifts its removable vertices, A-089 §3. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B Q : Finset V} {x y z : V}

def Lifts (G : SimpleGraph V) (J L : Finset V) : Prop :=
  L ⊆ J ∧ ¬ ColOn G L 5 ∧ removable G L 5 ⊆ removable G J 5

structure Kernel (G : SimpleGraph V) [DecidableRel G.Adj] (J L : Finset V) : Prop where
  sub : L ⊆ J
  bad : ¬ ColOn G L 5
  rem : removable G L 5 ⊆ removable G J 5
  least : ∀ S, Lifts G J S → L.card ≤ S.card
  deg : ∀ x ∈ J, degIn G J x ≤ 6
  hole : (removable G J 5).Nonempty
  free : ∀ Q ⊆ J, ¬ G.IsNClique 6 Q

theorem kernel_exists (bad : ¬ ColOn G J 5)
    (deg : ∀ x ∈ J, degIn G J x ≤ 6) (hole : (removable G J 5).Nonempty)
    (free : ∀ Q ⊆ J, ¬ G.IsNClique 6 Q) : ∃ L, Kernel G J L := by
  classical
  let S := J.powerset.filter (Lifts G J)
  have h : J ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Subset.rfl,bad,Subset.rfl⟩
  obtain ⟨L,hl,m⟩ := exists_min_image S card ⟨J,h⟩
  obtain ⟨a,b,c⟩ := (mem_filter.mp hl).2
  exact ⟨L,a,b,c,fun T ht => m _ (mem_filter.mpr ⟨mem_powerset.mpr ht.1,ht⟩),deg,hole,free⟩

namespace Kernel
theorem restrict (k : Kernel G J L) (hx : x ∈ removable G J 5) : x ∈ removable G L 5 := by
  obtain ⟨_,c⟩ := mem_removable.mp hx
  refine mem_removable.mpr ⟨?_,c.mono (erase_subset_erase x k.sub)⟩
  by_contra h
  apply k.bad (c.mono ?_)
  intro v hv
  exact mem_erase.mpr ⟨by grind,k.sub hv⟩

theorem low (k : Kernel G J L) (hx : x ∈ L) : 5 ≤ degIn G L x := by
  by_contra! d
  refine (card_lt_card (erase_ssubset hx)).not_ge (k.least (L.erase x)
    ⟨(erase_subset ..).trans k.sub,fun c => k.bad (colOn_of_degIn_lt c d),?_⟩)
  intro v hv
  obtain ⟨h,c⟩ := mem_removable.mp hv
  rw [erase_right_comm] at c
  exact k.rem (mem_removable.mpr ⟨(mem_erase.mp h).2,colOn_of_degIn_lt c
    ((degIn_mono (erase_subset ..) x).trans_lt d)⟩)

theorem high (k : Kernel G J L) (hx : x ∈ L) : degIn G L x ≤ 6 :=
  (degIn_mono k.sub x).trans (k.deg x (k.sub hx))

theorem full (k : Kernel G J L) (hx : x ∈ highs G L) :
    x ∈ removable G J 5 ∧ degIn G J x = 6 ∧ ∀ y ∈ J, G.Adj x y → y ∈ L := by
  obtain ⟨a,b,d⟩ := mem_highs.mp hx
  have e := le_antisymm (k.deg x (k.sub a)) (d ▸ degIn_mono k.sub x)
  have ee : anchors G L x = anchors G J x :=
    eq_of_subset_of_card_le (filter_subset_filter _ k.sub) (show degIn G J x ≤ degIn G L x by omega)
  refine ⟨k.rem (mem_removable.mpr ⟨a,b⟩),e,fun y hy he => ?_⟩
  have h : y ∈ anchors G L x := by rw [ee]; exact mem_anchors.mpr ⟨hy,he⟩
  exact (mem_anchors.mp h).1

theorem high_fork (k : Kernel G J L) : ∃ x ∈ highs G L, 2 ≤ degIn G (highs G L) x := by
  obtain ⟨y,hy⟩ := k.hole
  by_contra! h
  obtain ⟨Q,s,c⟩ := matchingTheorem_of_hyper (G := G) Hyper.hyperMatching L k.bad
    ⟨y,k.restrict hy⟩ (fun _ hx => k.high (mem_removable.mp hx).1)
    (fun v hv => Nat.le_of_lt_succ (h v hv))
  exact k.free Q (s.trans k.sub) c

theorem high_count (k : Kernel G J L) : 3 ≤ (highs G L).card := by
  obtain ⟨x,hx,d⟩ := k.high_fork
  have s : anchors G (highs G L) x ⊆ (highs G L).erase x :=
    fun _ h => mem_erase_of_mem_anchors h
  have := d.trans (card_le_card s)
  have := card_erase_add_one hx
  omega

theorem total (k : Kernel G J L) : 5 * L.card + 3 ≤ e2 G L := by
  have sub : highs G L ⊆ L := fun v h => (mem_highs.mp h).1
  have h := k.high_count
  have hc := card_sdiff_add_card_eq_card sub
  have e := sum_sdiff (f := degIn G L) sub
  have s := sum_le_sum (s := L \ highs G L) (fun v hv => k.low (mem_sdiff.mp hv).1)
  have t := sum_congr (s₁ := highs G L) rfl (fun v hv => (mem_highs.mp hv).2.2)
  rw [sum_const,smul_eq_mul] at s t
  unfold e2
  change (∑ i ∈ highs G L, degIn G L i) = (highs G L).card * 6 at t
  omega

/-- If fewer than five edges separate A and B, every colouring after
an omission in the uncolourable side extends to both sides. -/
theorem cut_aux (k : Kernel G J L) (eq : A ∪ B = L) (dj : Disjoint A B)
    (hn : A.Nonempty) (ha : ColOn G A 5) : 5 ≤ links G A B := by
  by_contra! h
  have sb : B ⊆ L := eq ▸ subset_union_right
  have lt : B ⊂ L := by
    obtain ⟨v,hv⟩ := hn
    exact (ssubset_iff_of_subset sb).mpr ⟨v,eq ▸ mem_union_left _ hv,disjoint_left.mp dj hv⟩
  refine (card_lt_card lt).not_ge (k.least B ⟨sb.trans k.sub,?_,?_⟩)
  · intro hb
    exact k.bad (eq ▸ color_join ha hb h)
  · intro v hv
    obtain ⟨b,hc⟩ := mem_removable.mp hv
    apply k.rem
    refine mem_removable.mpr ⟨sb b,?_⟩
    have hl := (links_mono G (Subset.rfl (s := A)) (erase_subset v B)).trans_lt h
    have hh := color_join ha hc hl
    rwa [← eq,erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp dj b)]

theorem cut_lower (k : Kernel G J L) (eq : A ∪ B = L) (dj : Disjoint A B)
    (a : A.Nonempty) (b : B.Nonempty) : 5 ≤ links G A B := by
  obtain ⟨v,hv⟩ := k.hole
  obtain ⟨hl,hc⟩ := mem_removable.mp (k.restrict hv)
  rw [← eq] at hl hc
  rcases mem_union.mp hl with ha|hb
  · rw [links_symm]
    exact k.cut_aux ((union_comm _ _).trans eq) dj.symm b (hc.mono fun u hu =>
      mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp dj ha hu,mem_union_right _ hu⟩)
  · exact k.cut_aux eq dj a (hc.mono fun u hu =>
      mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp dj hu hb,mem_union_left _ hu⟩)

end Kernel
end BK9.Reverse

end

/-! ## Reverse.Pair -/

section
/-! The two-node covering case of A-089 §3. Pick the colour of z first on
both cliques. A relative shift of the other four colours then suffices. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B : Finset V} {z : V}

namespace Kernel

theorem large (k : Kernel G J L) : 7 ≤ L.card := by
  obtain ⟨x,hx,d⟩ := k.high_fork
  obtain ⟨a,b,h⟩ := mem_highs.mp hx
  have hsub : anchors G L x ⊆ L.erase x := fun _ hv => mem_erase_of_mem_anchors hv
  have := card_le_card hsub
  have := card_erase_add_one a
  unfold degIn at h
  omega

theorem miss (k : Kernel G J L) (ha : G.IsNClique 5 A) (s : A ⊆ J) (hz : z ∈ J) :
    (A \ anchors G A z).Nonempty := by
  by_contra! h
  apply k.free (insert z A) (insert_subset_iff.mpr ⟨hz,s⟩)
  refine ha.insert fun b hb => ?_
  have hm : b ∈ anchors G A z := by
    by_contra n
    have g := mem_sdiff.mpr ⟨hb,n⟩
    rw [h] at g
    exact notMem_empty b g
  exact (mem_anchors.mp hm).2

theorem neighbours_other (k : Kernel G J L) (ha : G.IsNClique 5 A) (s : A ⊆ J)
    (t : B ⊆ J) (d : Disjoint A B) : ∀ x ∈ A, degIn G B x ≤ 2 := by
  intro x hx
  have := (degIn_mono (union_subset s t) x).trans (k.deg _ (s hx))
  rw [degIn_union d] at this
  have := clique_deg ha hx
  omega

theorem avoid (k : Kernel G J L) (ha : G.IsNClique 5 A) (hb : G.IsNClique 5 B)
    (s : A ⊆ J) (t : B ⊆ J) (d : Disjoint A B) (hz : z ∈ J) (e : links G A B ≤ 3) :
    ∃ x ∈ A, ∃ y ∈ B, ¬ G.Adj z x ∧ ¬ G.Adj z y ∧ ¬ G.Adj x y := by
  let M := A \ anchors G A z
  let N := B \ anchors G B z
  obtain ⟨a,am⟩ := k.miss ha s hz
  obtain ⟨b,bn⟩ := k.miss hb t hz
  by_contra! no
  have comp : ∀ x ∈ M, ∀ y ∈ N, G.Adj x y := by
    intro x hx y hy
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    obtain ⟨l,m⟩ := mem_sdiff.mp hy
    exact no x i y l (fun f => j (mem_anchors.mpr ⟨i,f⟩)) (fun f => m (mem_anchors.mpr ⟨l,f⟩))
  have le : ∀ x ∈ M, N.card ≤ degIn G B x := by
    intro x hx
    exact card_le_card fun y hy => mem_anchors.mpr ⟨(mem_sdiff.mp hy).1,comp x hx y hy⟩
  have ln := (le a am).trans (k.neighbours_other ha s t d a (mem_sdiff.mp am).1)
  have lm : M.card ≤ 2 := by
    refine le_trans ?_ (k.neighbours_other hb t s d.symm b (mem_sdiff.mp bn).1)
    exact card_le_card fun x hx => mem_anchors.mpr ⟨(mem_sdiff.mp hx).1,(comp x hx b bn).symm⟩
  have cnt : 4 ≤ M.card + N.card := by
    have h := (degIn_mono (union_subset s t) z).trans (k.deg z hz)
    rw [degIn_union d] at h
    have p := card_sdiff_add_card_eq_card (show anchors G A z ⊆ A from filter_subset ..)
    have q := card_sdiff_add_card_eq_card (show anchors G B z ⊆ B from filter_subset ..)
    unfold M N
    unfold degIn at h
    rw [ha.card_eq] at p
    rw [hb.card_eq] at q
    omega
  have sum : (∑ _x ∈ M, N.card) ≤ 3 :=
    (sum_le_sum le).trans ((links_mono G (show M ⊆ A from sdiff_subset) Subset.rfl).trans e)
  rw [sum_const,smul_eq_mul,show M.card = 2 by omega, show N.card = 2 by omega] at sum
  contradiction

theorem impossible_pair (k : Kernel G J L) (ha : G.IsNClique 5 A) (hb : G.IsNClique 5 B)
    (d : Disjoint A B) (eq : L = insert z (A ∪ B)) (e : links G A B ≤ 3) : False := by
  have s : insert z (A ∪ B) ⊆ J := eq ▸ k.sub
  obtain ⟨hz,u⟩ := insert_subset_iff.mp s
  obtain ⟨x,hx,y,hy,zx,zy,xy⟩ := k.avoid ha hb (subset_union_left.trans u)
    (subset_union_right.trans u) d hz e
  have c4 : ColOn G (A.erase x ∪ B.erase y) 4 := by
    apply color_join
    · apply colOn_of_card_le; rw [card_erase_of_mem hx,ha.card_eq]
    · apply colOn_of_card_le; rw [card_erase_of_mem hy,hb.card_eq]
    · exact Nat.lt_succ_of_le ((links_mono G (erase_subset ..) (erase_subset ..)).trans e)
  have c1 : ColOn G {x,y,z} 1 := by
    refine ⟨fun _ => 0,by simp,?_⟩
    have xz := fun h : G.Adj x z => zx h.symm
    have yz := fun h : G.Adj y z => zy h.symm
    have yx := fun h : G.Adj y x => xy h.symm
    simp [zx,zy,xy]
    exact ⟨xz,yx,yz⟩
  apply k.bad
  apply (colOn_union_add c4 c1).mono
  rw [eq]
  intro v
  simp only [mem_insert,mem_erase,mem_union,mem_singleton]
  tauto

end Kernel
end BK9.Reverse

end

/-! ## Reverse.Disjoint -/

section
/-! In the six-clique-free case none of the sparsely attached nodes
can touch a least obstruction with lifting. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P W N : Finset V} {z : V} {X Y : Finset (Finset V)}

namespace Kernel
theorem meets (k : Kernel G J L) (c : G.IsNClique 5 P) (s : P ⊆ J)
    (h : ¬ Disjoint L P) : 4 ≤ (P ∩ L).card := by
  obtain ⟨p,pl,pp⟩ := not_disjoint_iff.mp h
  have t := (degIn_mono (union_subset k.sub ((sdiff_subset (t := L)).trans s)) p).trans
    (k.deg p (k.sub pl))
  rw [degIn_union disjoint_sdiff_self_right] at t
  have b : (P \ L).card ≤ degIn G (P \ L) p := by
    apply card_le_card
    intro x hx
    exact mem_anchors.mpr ⟨hx,c.isClique pp (mem_sdiff.mp hx).1
      (by rintro rfl; exact (mem_sdiff.mp hx).2 pl)⟩
  have := k.low pl
  have := card_sdiff_add_card_inter P L
  have := c.card_eq
  omega

theorem outside (k : Kernel G J L) (n : Nodes G (J.erase z) Y)
    (t : ∀ P ∈ Y, ¬ Disjoint L P) :
    e2 G (cut Y ∩ L) + 8 * (cut Y \ L).card ≤ e2 G (cut Y) := by
  have h : ∀ x ∈ cut Y \ L, 4 ≤ degIn G (cut Y ∩ L) x := by
    intro x hx
    obtain ⟨w,g⟩ := mem_sdiff.mp hx
    obtain ⟨Q,hq,xq⟩ := mem_biUnion.mp w
    have c := (n Q hq).2.1
    refine (k.meets c ((n Q hq).1.trans (erase_subset ..)) (t Q hq)).trans (card_le_card ?_)
    intro y hy
    obtain ⟨p,u⟩ := mem_inter.mp hy
    exact mem_anchors.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨Q,hq,p⟩,u⟩,
      c.isClique xq p (by rintro rfl; contradiction)⟩
  have b := sum_le_sum h
  rw [sum_const,smul_eq_mul] at b
  change _ ≤ links G _ _ at b
  have d : Disjoint (cut Y \ L) (cut Y ∩ L) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 (mem_inter.mp hv).2
  have e := edges_join G d
  rw [sdiff_union_inter] at e
  omega

theorem remainder (k : Kernel G J L) (hz : z ∈ L) (s : A ⊆ L) (u : z ∉ A)
    (h : L \ insert z A ⊆ N) (neq : L ≠ insert z A) :
    5 * A.card + 5 ≤ e2 G A + 2 * links G A N + 6 := by
  let C := L \ insert z A
  have sub := insert_subset_iff.mpr ⟨hz,s⟩
  have eq : insert z A ∪ C = L := union_sdiff_of_subset sub
  have dc : Disjoint (insert z A) C := disjoint_sdiff_self_right
  have nc : C.Nonempty := by
    by_contra! e
    rw [e,union_empty] at eq
    exact neq eq.symm
  have b := k.cut_lower eq dc (insert_nonempty ..) nc
  have d : Disjoint A {z} := disjoint_singleton_right.mpr u
  rw [← union_singleton] at eq dc b
  rw [links_symm,links_union G _ d,links_symm G C A,links_symm G C {z}] at b
  have a := sum_le_sum (s := A) fun x hx => k.low (s hx)
  rw [sum_const,smul_eq_mul] at a
  change _ ≤ links G A L at a
  rw [← eq,links_union G _ dc,links_union G _ d,links_symm G A {z}] at a
  have g := k.high hz
  rw [← eq,degIn_union dc,degIn_union d] at g
  change _ ≤ links G A A + _ + _ at a
  simp only [links, sum_singleton] at a b
  have l := links_mono G (Subset.rfl (s := A)) h
  unfold links at l ⊢
  unfold e2
  change (∑ v ∈ A, degIn G C v) ≤ _ at l
  omega

theorem miss_marks (k : Kernel G J L) (hz : z ∈ L) (m : Marks G (J.erase z) X) :
    Disjoint L (cut X) := by
  classical
  by_contra bad
  let Y := X.filter (fun P => ¬ Disjoint L P)
  let A := cut Y ∩ L
  let N := keep (J.erase z) X
  have s : Y ⊆ X := filter_subset ..
  have n := m.nodes.mono s
  have mem : ∀ x ∈ L, x ∈ cut X → x ∈ A := by
    intro x hx h
    obtain ⟨Q,q,u⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨Q,mem_filter.mpr
      ⟨q,fun d => disjoint_left.mp d hx u⟩,u⟩,hx⟩
  obtain ⟨x,hx,h⟩ := not_disjoint_iff.mp bad
  obtain ⟨Q,q,_⟩ := mem_biUnion.mp (mem_inter.mp (mem x hx h)).1
  have yn : Y.Nonempty := ⟨Q,q⟩
  have u : z ∉ A := fun e => (mem_erase.mp (n.sub (mem_inter.mp e).1)).1 rfl
  have sub : A ⊆ L := inter_subset_right
  have o := k.outside n (fun _ h => (mem_filter.mp h).2)
  have t : A ⊆ cut Y := inter_subset_left
  have l := links_mono G t (Subset.rfl (s := N))
  have b : e2 G (cut Y) + 2 * links G (cut Y) N < 24 * Y.card := m.sparse s yn
  have even := even_edges G (cut Y)
  have c := card_sdiff_add_card_inter (cut Y) L
  change _ + A.card = _ at c
  change e2 G A + _ ≤ _ at o
  rw [n.count] at c
  have d : L \ insert z A ⊆ N := by
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    simp only [mem_insert, not_or] at b
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨b.1,k.sub a⟩,fun f => b.2 (mem v a f)⟩
  have eq : L = insert z A := by
    by_contra ne
    have := k.remainder hz sub u d ne
    omega
  have le := k.total
  have large := k.large
  have up := (degIn_mono sub z).trans (k.high hz)
  rw [eq,card_insert_of_notMem u,e2_insert u] at le
  rw [eq,card_insert_of_notMem u] at large
  have same := eq_of_subset_of_card_le t (by rw [n.count]; omega)
  have two : Y.card = 2 := by omega
  have sp : e2 G (cut Y) ≤ 46 := by omega
  rw [same] at eq
  obtain ⟨P,R,ne,g⟩ := card_eq_two.mp two
  rw [g] at n eq sp
  have hp : P ∈ ({P,R} : Finset (Finset V)) := by simp
  have hr : R ∈ ({P,R} : Finset (Finset V)) := by simp
  have cp := (n _ hp).2.1
  have cr := (n _ hr).2.1
  have dj : Disjoint P R := n.disj hp hr ne
  simp only [cut,biUnion_insert,singleton_biUnion,id] at eq sp
  rw [edges_join G dj,five_edges cp,five_edges cr] at sp
  exact k.impossible_pair cp cr dj eq (by omega)

end Kernel
end BK9.Reverse

end

/-! ## Reverse.Swap -/

section
/-! Moving an unmarked omission without changing any marked node. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P : Finset V} {y z : V} {X Y : Finset (Finset V)}

/-- Fragment of A-045 used here. -/
def Overlap (G : SimpleGraph V) : Prop :=
  ∀ A B, G.IsNClique 6 A → G.IsNClique 6 B → Hit A B → 5 ≤ (A ∩ B).card

omit [DecidableRel G.Adj] in
theorem Overlap.parts (a : Overlap G) : Parts G := by
  intro A B C ca cb cc h g d
  have u : A ∩ B ∪ (B ∩ C) ⊆ B := union_subset inter_subset_right inter_subset_left
  have e := card_le_card u
  rw [card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_right d),
    cb.card_eq] at e
  have := a _ _ ca cb h
  have := a _ _ cb cc g
  omega

omit [DecidableEq V] in
theorem miss_deg (s : ∀ v ∈ A, ¬ G.Adj z v) : degIn G A z = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun _ hv =>
    s _ (mem_anchors.mp hv).1 (mem_anchors.mp hv).2

omit [DecidableEq V] in
theorem miss_of_deg (s : degIn G A z = 0) : ∀ v ∈ A, ¬ G.Adj z v := by
  intro x hx e
  have t : x ∈ anchors G A z := mem_anchors.mpr ⟨hx,e⟩
  rw [card_eq_zero.mp s] at t
  exact notMem_empty _ t

omit [DecidableRel G.Adj] in
theorem Nodes.lower (n : Nodes G J X) (m : y ∉ cut X) : Nodes G (J.erase y) X := by
  intro Q hq
  obtain ⟨s,c,K,hk,u,f⟩ := n _ hq
  refine ⟨?_,c,K,hk,u,fun R hr a v hv => f _ hr a (mem_inter.mpr
    ⟨(mem_inter.mp hv).1,(mem_erase.mp (mem_inter.mp hv).2).2⟩)⟩
  intro v hv
  exact mem_erase.mpr ⟨by rintro rfl; exact m (mem_biUnion.mpr ⟨Q,hq,hv⟩),s hv⟩

theorem Nodes.raise (a : Overlap G) (n : Nodes G (J.erase z) X)
    (h : degIn G (cut X) z = 0) : Nodes G J X := by
  intro Q hq
  obtain ⟨s,c,K,hk,u,f⟩ := n _ hq
  refine ⟨s.trans (erase_subset ..),c,K,hk,u,fun R hr r v hv => ?_⟩
  obtain ⟨vr,vj⟩ := mem_inter.mp hv
  apply f _ hr r
  refine mem_inter.mpr ⟨vr,mem_erase.mpr ⟨?_,vj⟩⟩
  rintro rfl
  have d : Disjoint (R ∩ K) Q := by
    apply disjoint_left.mpr
    intro w hw wq
    exact miss_of_deg h w (mem_biUnion.mpr ⟨Q,hq,wq⟩)
      (hr.isClique vr (mem_inter.mp hw).1 (mem_erase.mp (s wq)).1.symm)
  have e := card_le_card (union_subset (inter_subset_right (s₁ := R)) u)
  rw [card_union_of_disjoint d,hk.card_eq,c.card_eq] at e
  have := a _ _ hr hk r
  omega

theorem erase_score (hy : y ∈ J) (m : y ∉ cut X) :
    score G (J.erase y) X + 2 * degIn G (keep J X) y = score G J X := by
  have e := e2_erase (G := G) (show y ∈ keep J X from mem_sdiff.mpr ⟨hy,m⟩)
  have eq : (keep J X).erase y = keep (J.erase y) X := by ext; simp [keep,and_assoc]
  rw [eq] at e
  unfold score
  omega

variable [Fintype V]

theorem Best.preserves (b : Best G (J.erase y) X) (hy : y ∈ J) (hz : z ∈ J)
    (d : degIn G J y ≤ 6) (f : degIn G J z = 6)
    (s : MaxSplit G (J.erase z)) (a : Overlap G) (n : Marks G (J.erase z) Y)
    (m : y ∉ cut Y) (h : degIn G (cut Y) z = 0) :
    Best G (J.erase z) X ∧ degIn G J y = 6 ∧ degIn G (cut X) y = 0 ∧ degIn G (cut X) z = 0 := by
  have r := Nodes.raise a n.nodes h
  have k := b.marks.best Y (r.lower m)
  have u := b.minScore _ _ s n
  have t := erase_score (G := G) hy m
  have v := erase_score (G := G) hz (X := Y) (fun g => (mem_erase.mp (n.nodes.sub g)).1 rfl)
  have p (x : V) : degIn G J x = degIn G (cut Y) x + degIn G (keep J Y) x := by
    unfold keep
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset r.sub]
  have := p y
  have := p z
  have e : score G (J.erase z) Y = score G (J.erase y) X := by omega
  have eq : score G (J.erase y) Y = score G (J.erase y) X := by omega
  have l := b.marks.le (show Peak G (J.erase y) Y from
    ⟨r.lower m,fun W w => (b.marks.best _ w).trans eq.ge⟩)
  have w := b.minKeep _ _ s n e
  have c := n.nodes.size
  have g := b.marks.nodes.size
  rw [card_erase_of_mem hz] at c
  rw [card_erase_of_mem hy] at g
  have eqXY := eq_of_subset_of_card_le l (by omega)
  subst Y
  exact ⟨b.change s n e (by omega),by omega,by omega,h⟩

end BK9.Reverse

end

/-! ## Reverse.Merge -/

section
/-! Adapted from BK9.MuleLemmas.merge in evidence/lean/BK9/MuleLemmas.lean.
For a pair of independent sets, count only one neighbour for the opposite
merged set, using the image condition in the degree check. -/
open Finset
namespace BK9.Reverse
open MuleLists MuleLemmas
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem merge_sharp (hG : ChildMinimal G) (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (hle : ∀ u v, G.Adj u v → G₁.Adj u v) {R S T : Finset V}
    (hS : S ⊆ R) (hT : T ⊆ R) (hST : Disjoint S T) (iS : Indep G₁ S) (iT : Indep G₁ T)
    (hsmall : R ≠ univ ∨ 2 ≤ S.card)
    (hdeg : ∀ v ∈ R, v ∉ S → v ∉ T → degIn G₁ R v ≤ 9)
    (nS : (nb G₁ (R \ (S ∪ T)) S).card + 1 ≤ 9)
    (nT : (nb G₁ (R \ (S ∪ T)) T).card + 1 ≤ 9)
    (k0 : ∀ K ⊆ R \ (S ∪ T), K.card = 9 → CliqueOn G₁ K → False)
    (kS : ∀ K ⊆ nb G₁ (R \ (S ∪ T)) S, K.card = 8 → CliqueOn G₁ K → False)
    (kT : ∀ K ⊆ nb G₁ (R \ (S ∪ T)) T, K.card = 8 → CliqueOn G₁ K → False)
    (kST : ∀ K, K ⊆ nb G₁ (R \ (S ∪ T)) S → K ⊆ nb G₁ (R \ (S ∪ T)) T → K.card = 7 →
      CliqueOn G₁ K → False) :
    ∃ c, Good G₁ c R ∧ (∀ u ∈ S, ∀ v ∈ S, c u = c v) ∧ ∀ u ∈ T, ∀ v ∈ T, c u = c v := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, -⟩
  · refine ⟨fun _ => 0, ⟨fun v hv => absurd hv (notMem_empty v), fun v hv =>
      absurd hv (notMem_empty v)⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, S.Nonempty → s ∈ S := by
    by_cases h : S.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r₀, fun h' => absurd h' h⟩
  obtain ⟨t, ht⟩ : ∃ t, T.Nonempty → t ∈ T := by
    by_cases h : T.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r₀, fun h' => absurd h' h⟩
  have dST : ∀ v, v ∈ S → v ∈ T → False := fun v h h' => Finset.disjoint_left.mp hST h h'
  obtain ⟨f, fS, fT, f0⟩ : ∃ f : V → V, (∀ v ∈ S, f v = s) ∧ (∀ v ∈ T, f v = t) ∧
      ∀ v, v ∉ S → v ∉ T → f v = v := by
    refine ⟨fun v => if v ∈ S then s else if v ∈ T then t else v, ?_, ?_, ?_⟩
    · intro v hv; simp [hv]
    · intro v hv
      have h : v ∉ S := fun h => dST v h hv
      simp [hv, h]
    · intro v h1 h2; simp [h1, h2]
  -- membership of `f v` tells where `v` lies
  have gS : ∀ v, f v ∈ S → v ∈ S := by
    intro v hv
    by_contra h
    by_cases h' : v ∈ T
    · rw [fT v h'] at hv; exact dST t hv (ht ⟨v, h'⟩)
    · rw [f0 v h h'] at hv; exact h hv
  have gT : ∀ v, f v ∈ T → v ∈ T := by
    intro v hv
    by_contra h
    by_cases h' : v ∈ S
    · rw [fS v h'] at hv; exact dST s (hs ⟨v, h'⟩) hv
    · rw [f0 v h' h] at hv; exact h hv
  have mS : ∀ v ∈ S, f v ∈ S := fun v hv => by rw [fS v hv]; exact hs ⟨v, hv⟩
  have mT : ∀ v ∈ T, f v ∈ T := fun v hv => by rw [fT v hv]; exact ht ⟨v, hv⟩
  have g0 : ∀ v, f v ∉ S → f v ∉ T → f v = v :=
    fun v h1 h2 => f0 v (fun h => h1 (mS v h)) (fun h => h2 (mT v h))
  have fR : ∀ v ∈ R, f v ∈ R := by
    intro v hv
    by_cases h1 : v ∈ S
    · exact hS (mS v h1)
    · by_cases h2 : v ∈ T
      · exact hT (mT v h2)
      · rw [f0 v h1 h2]; exact hv
  let G' : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ ∃ u ∈ R, ∃ v ∈ R, f u = a ∧ f v = b ∧ G₁.Adj u v
      symm := ⟨by
        rintro a b ⟨hab, u, hu, v, hv, h1, h2, h3⟩
        exact ⟨hab.symm, v, hv, u, hu, h2, h1, h3.symm⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hA : R.image f ≠ univ := by
    intro h
    rcases hsmall with h1 | h1
    · refine h1 (univ_subset_iff.mp ?_)
      rw [← h]
      exact image_subset_iff.mpr fR
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
      have key : ∀ a ∈ S, a = s := by
        intro a ha
        obtain ⟨v, -, hv⟩ := mem_image.mp (by rw [h]; exact mem_univ a : a ∈ R.image f)
        rw [← hv]
        exact fS v (gS v (by rw [hv]; exact ha))
      exact hab ((key a ha).trans (key b hb).symm)
  have X0 : ∀ v ∈ R, v ∉ S → v ∉ T → v ∈ R \ (S ∪ T) := by
    intro v h1 h2 h3
    exact mem_sdiff.mpr ⟨h1, fun h => (mem_union.mp h).elim h2 h3⟩
  -- neighbours of the merged vertices
  have nbS : ∀ a b, a ∈ S → G'.Adj a b → b ∈ nb G₁ (R \ (S ∪ T)) S ∨ b ∈ T := by
    rintro a b ha ⟨-, u, hu, v, hv, h1, h2, h3⟩
    have huS : u ∈ S := gS u (by rw [h1]; exact ha)
    by_cases hvT : v ∈ T
    · right; rw [← h2]; exact mT v hvT
    · have hvS : v ∉ S := fun h => iS u huS v h h3
      left
      rw [← h2, f0 v hvS hvT]
      exact mem_nb.mpr ⟨X0 v hv hvS hvT, u, huS, h3⟩
  have nbT : ∀ a b, a ∈ T → G'.Adj a b → b ∈ nb G₁ (R \ (S ∪ T)) T ∨ b ∈ S := by
    rintro a b ha ⟨-, u, hu, v, hv, h1, h2, h3⟩
    have huT : u ∈ T := gT u (by rw [h1]; exact ha)
    by_cases hvS : v ∈ S
    · right; rw [← h2]; exact mS v hvS
    · have hvT : v ∉ T := fun h => iT u huT v h h3
      left
      rw [← h2, f0 v hvS hvT]
      exact mem_nb.mpr ⟨X0 v hv hvS hvT, u, huT, h3⟩
  have edge : ∀ u ∈ R, ∀ v ∈ R, G₁.Adj u v → G'.Adj (f u) (f v) := by
    intro u hu v hv huv
    refine ⟨?_, u, hu, v, hv, rfl, rfl, huv⟩
    intro he
    by_cases h1 : u ∈ S
    · exact iS u h1 v (gS v (he ▸ mS u h1)) huv
    · by_cases h2 : u ∈ T
      · exact iT u h2 v (gT v (he ▸ mT u h2)) huv
      · have h3 : v ∉ S := fun h => h1 (gS u (he ▸ mS v h))
        have h4 : v ∉ T := fun h => h2 (gT u (he ▸ mT v h))
        rw [f0 u h1 h2, f0 v h3 h4] at he
        exact huv.ne he
  have hcol : ColOn G' (R.image f) 8 := by
    refine hG.child G' f R hA ?_ ?_ ?_
    · intro u hu v hv huv
      exact edge u hu v hv (hle u v huv)
    · intro a ha
      by_cases h1 : a ∈ S
      · refine (card_le_card (t := nb G₁ (R \ (S ∪ T)) S ∪ {t}) ?_).trans
          ((card_union_le _ _).trans (by simpa only [card_singleton] using nS))
        intro b hb
        apply mem_union.mpr
        refine (nbS a b h1 (mem_anchors.mp hb).2).imp_right fun bh => ?_
        obtain ⟨v, -, rfl⟩ := mem_image.mp (mem_anchors.mp hb).1
        exact mem_singleton.mpr (fT v (gT v bh))
      · by_cases h2 : a ∈ T
        · refine (card_le_card (t := nb G₁ (R \ (S ∪ T)) T ∪ {s}) ?_).trans
            ((card_union_le _ _).trans (by simpa only [card_singleton] using nT))
          intro b hb
          apply mem_union.mpr
          refine (nbT a b h2 (mem_anchors.mp hb).2).imp_right fun bh => ?_
          obtain ⟨v, -, rfl⟩ := mem_image.mp (mem_anchors.mp hb).1
          exact mem_singleton.mpr (fS v (gS v bh))
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
          have h3 := g0 v h1 h2
          rw [h3] at h1 h2 ⊢
          refine (card_le_card (t := (anchors G₁ R v).image f) ?_).trans
            (card_image_le.trans (hdeg v hv h1 h2))
          intro b hb
          obtain ⟨-, u, hu, w, hw, e1, e2, e3⟩ := (mem_anchors.mp hb).2
          have : u = v := by
            rw [← g0 u (by rw [e1]; exact h1) (by rw [e1]; exact h2), e1]
          subst this
          exact mem_image.mpr ⟨w, mem_anchors.mpr ⟨hw, e3⟩, e2⟩
    · intro K hK hcl
      have hKadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G'.Adj a b := fun a ha b hb hab =>
        hcl.isClique ha hb hab
      have hKc := hcl.card_eq
      have hKS : (K ∩ S).card ≤ 1 := by
        refine card_le_one.mpr ?_
        have : ∀ a ∈ K ∩ S, a = s := by
          intro a ha
          obtain ⟨v, -, rfl⟩ := mem_image.mp (hK (mem_inter.mp ha).1)
          exact fS v (gS v (mem_inter.mp ha).2)
        intro a ha b hb
        rw [this a ha, this b hb]
      have hKT : (K ∩ T).card ≤ 1 := by
        refine card_le_one.mpr ?_
        have : ∀ a ∈ K ∩ T, a = t := by
          intro a ha
          obtain ⟨v, -, rfl⟩ := mem_image.mp (hK (mem_inter.mp ha).1)
          exact fT v (gT v (mem_inter.mp ha).2)
        intro a ha b hb
        rw [this a ha, this b hb]
      let K0 := K \ (S ∪ T)
      have hK0 : K0 ⊆ R \ (S ∪ T) := by
        intro a ha
        obtain ⟨haK, haST⟩ := mem_sdiff.mp ha
        obtain ⟨v, hv, rfl⟩ := mem_image.mp (hK haK)
        exact mem_sdiff.mpr ⟨fR v hv, haST⟩
      have hcard : K0.card + (K ∩ S).card + (K ∩ T).card = 9 := by
        have h1 := card_sdiff_add_card_inter K (S ∪ T)
        rw [inter_union_distrib_left, card_union_of_disjoint
          (hST.mono inter_subset_right inter_subset_right)] at h1
        have : K0.card = (K \ (S ∪ T)).card := rfl
        omega
      have h0 : ∀ u, f u ∈ K0 → f u = u := fun u hu => by
        have := (mem_sdiff.mp hu).2
        exact g0 u (fun h => this (mem_union_left _ h)) (fun h => this (mem_union_right _ h))
      have hKcl : CliqueOn G₁ K0 := by
        intro a ha b hb hab
        obtain ⟨-, u, hu, v, hv, e1, e2, e3⟩ :=
          hKadj a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab
        rw [← e1] at ha
        rw [← e2] at hb
        rw [← e1, ← e2, h0 u ha, h0 v hb]
        exact e3
      have inS : (K ∩ S).Nonempty → K0 ⊆ nb G₁ (R \ (S ∪ T)) S := by
        rintro ⟨a, ha⟩ b hb
        obtain ⟨haK, haS⟩ := mem_inter.mp ha
        obtain ⟨hbK, hbS⟩ := mem_sdiff.mp hb
        have hab : a ≠ b := fun h => hbS (mem_union_left _ (h ▸ haS))
        exact (nbS a b haS (hKadj a haK b hbK hab)).resolve_right
          fun h => hbS (mem_union_right _ h)
      have inT : (K ∩ T).Nonempty → K0 ⊆ nb G₁ (R \ (S ∪ T)) T := by
        rintro ⟨a, ha⟩ b hb
        obtain ⟨haK, haS⟩ := mem_inter.mp ha
        obtain ⟨hbK, hbS⟩ := mem_sdiff.mp hb
        have hab : a ≠ b := fun h => hbS (mem_union_right _ (h ▸ haS))
        exact (nbT a b haS (hKadj a haK b hbK hab)).resolve_right
          fun h => hbS (mem_union_left _ h)
      rcases (K ∩ S).eq_empty_or_nonempty with e1 | e1 <;>
        rcases (K ∩ T).eq_empty_or_nonempty with e2 | e2
      · rw [e1, e2, card_empty] at hcard
        exact k0 K0 hK0 (by omega) hKcl
      · have := card_pos.mpr e2
        rw [e1, card_empty] at hcard
        exact kT K0 (inT e2) (by omega) hKcl
      · have := card_pos.mpr e1
        rw [e2, card_empty] at hcard
        exact kS K0 (inS e1) (by omega) hKcl
      · have := card_pos.mpr e1
        have := card_pos.mpr e2
        exact kST K0 (inS e1) (inT e2) (by omega) hKcl
  obtain ⟨d, hd1, hd2⟩ := hcol
  refine ⟨fun v => d (f v), ⟨fun v hv => hd1 _ (mem_image_of_mem f hv), ?_⟩, ?_, ?_⟩
  · intro u hu v hv huv
    exact hd2 _ (mem_image_of_mem f hu) _ (mem_image_of_mem f hv) (edge u hu v hv huv)
  · intro u hu v hv; simp only [fS u hu, fS v hv]
  · intro u hu v hv; simp only [fT u hu, fT v hv]

end BK9.Reverse

end

/-! ## Reverse.Overlap -/

section
/-! A-045, specialised to the absence of K₇. A single pair-merging
argument covers intersections of sizes two, three and four. -/
open Finset
namespace BK9.Reverse
open MuleLists MuleLemmas
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R D U F : Finset V} {p q r s : V}

theorem extend_pairs (g : Minimum G) {c : V → ℕ} (hc : Good G c R)
    (hd : Disjoint D R) (hp : p ∈ R) (hr : r ∈ R) (hq : q ∈ R) (hs : s ∈ R)
    (pq : p ≠ q) (ps : p ≠ s) (rq : r ≠ q) (rs : r ≠ s) (qs : q ≠ s)
    (cp : c p = c q) (cr : c r = c s)
    (h : ∀ v ∈ D, G.Adj v q ∧ G.Adj v s ∧ G.Adj v p ∧ G.Adj v r) :
    ∃ f, (∀ v ∈ R, f v = c v) ∧ Good G f (R ∪ D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨c,fun _ _ => rfl,by simpa using hc⟩
  | insert v D hv ih =>
    obtain ⟨f,e,d⟩ := ih (hd.mono_left (subset_insert ..)) fun x hx => h x (mem_insert_of_mem hx)
    have vr := disjoint_left.mp hd (mem_insert_self v D)
    have v0 : v ∉ R ∪ D := by simp [vr,hv]
    obtain ⟨vq,vs,_,_⟩ := h v (mem_insert_self ..)
    let N := anchors G (R ∪ D) v
    have sub : ({q,s} : Finset V) ⊆ N := insert_subset
      (mem_anchors.mpr ⟨mem_union_left _ hq,vq⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨mem_union_left _ hs,vs⟩))
    have small := card_sdiff_add_card_eq_card sub
    rw [card_pair qs] at small
    have deg : N.card ≤ 9 := (degIn_le_degree _ _).trans (g.degree_le v)
    have sz : (seen G f (R ∪ D) v).card ≤ 7 := by
      have t : seen G f (R ∪ D) v ⊆ (N \ {q,s}).image f := by
        intro a ha
        obtain ⟨x,hx,vx,rfl⟩ := mem_seen.mp ha
        by_cases xq : x = q
        · subst x
          exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨mem_anchors.mpr
            ⟨mem_union_left _ hp,(h v (mem_insert_self ..)).2.2.1⟩,by simp [pq,ps]⟩,
            by rw [e _ hp,e _ hq,cp]⟩
        by_cases xs : x = s
        · subst x
          exact mem_image.mpr ⟨r,mem_sdiff.mpr ⟨mem_anchors.mpr
            ⟨mem_union_left _ hr,(h v (mem_insert_self ..)).2.2.2⟩,by simp [rq,rs]⟩,
            by rw [e _ hr,e _ hs,cr]⟩
        exact mem_image_of_mem f (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨hx,vx⟩,by simp [xq,xs]⟩)
      exact (card_le_card t).trans (card_image_le.trans (by omega))
    obtain ⟨a,ha,n⟩ := exists_notMem_of_card (L := range 8) (F := seen G f (R ∪ D) v)
      (by rw [card_range]; omega)
    refine ⟨Function.update f v a,fun u hu => ?_,?_⟩
    · rw [Function.update_of_ne (fun e : u = v => vr (e ▸ hu)),e u hu]
    · rw [union_insert]
      exact extend_one d v0 (mem_range.mp ha) n

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_large (f : G.CliqueFree 7) (K : Finset V) (l : 7 ≤ K.card)
    (c : CliqueOn G K) : False := by
  obtain ⟨S,s,h⟩ := exists_subset_card_eq l
  exact f S ⟨fun _ ha _ hb => c _ (s ha) _ (s hb),h⟩

theorem forbid (g : Minimum G) (f : G.CliqueFree 7) (fs : F ⊆ U) (fl : 2 ≤ F.card)
    (many : ∀ v ∈ U, 5 ≤ degIn G U v)
    (full : ∀ v ∈ F, ∀ u ∈ U \ F, G.Adj v u)
    (hp : p ∈ U \ F) (hq : q ∈ U \ F) (hr : r ∈ U \ F) (hs : s ∈ U \ F)
    (npq : ¬ G.Adj p q) (nrs : ¬ G.Adj r s) (pq : p ≠ q) (pr : p ≠ r)
    (ps : p ≠ s) (rq : r ≠ q) (qs : q ≠ s) (rs : r ≠ s) : False := by
  let P : Finset V := {p,q} ∪ ({r,s} : Finset V)
  let R := (univ \ U) ∪ P
  let D := (U \ F) \ P
  have pu : P ⊆ U \ F := union_subset (insert_subset hp (singleton_subset_iff.mpr hq))
    (insert_subset hr (singleton_subset_iff.mpr hs))
  have a : {p,q} ⊆ R := subset_union_left.trans subset_union_right
  have b : {r,s} ⊆ R := subset_union_right.trans subset_union_right
  have bound : ∀ x ∈ U \ F, degIn G (R \ P) x ≤ 4 := by
    intro x hx
    have hl := many x (mem_sdiff.mp hx).1
    have o := deg_compl g.childMinimal U x
    refine (degIn_mono ?_ x).trans (show degIn G (univ \ U) x ≤ 4 by omega)
    intro u hu
    exact (mem_union.mp (mem_sdiff.mp hu).1).resolve_right (mem_sdiff.mp hu).2
  obtain ⟨c,hc,cp,cr⟩ := merge_sharp g.childMinimal G (fun _ _ e => e)
    a b (by simp [pr.symm,ps.symm,rq,qs.symm]) (indep_pair npq) (indep_pair nrs)
    (Or.inr (by rw [card_pair pq])) (fun v _ _ _ => (degIn_le_degree _ _).trans (g.degree_le v))
    (Nat.add_le_add_right (nb_pair_le.trans (Nat.add_le_add (bound _ hp) (bound _ hq))) 1)
    (Nat.add_le_add_right (nb_pair_le.trans (Nat.add_le_add (bound _ hr) (bound _ hs))) 1)
    (fun K _ h => no_large f K (by omega)) (fun K _ h => no_large f K (by omega))
    (fun K _ h => no_large f K (by omega)) (fun K _ _ h => no_large f K (by omega))
  have eq : R ∪ D = univ \ F := by
    ext v
    simp only [R,D,mem_union,mem_sdiff,mem_univ,true_and]
    have : v ∈ P → v ∈ U ∧ v ∉ F := fun h => mem_sdiff.mp (pu h)
    have : v ∈ F → v ∈ U := fun h => fs h
    tauto
  have dj : Disjoint D R := by
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨e,m⟩ := mem_sdiff.mp hv
    exact (mem_sdiff.mp ((mem_union.mp h).resolve_right m)).2 (mem_sdiff.mp e).1
  obtain ⟨w,e,hw⟩ := extend_greedy hc dj (by
    intro v hv
    have l := le_degIn_of_subset (G := G) (v := v) (Subset.refl F)
      (fun u hu => (full u hu v (mem_sdiff.mp hv).1).symm)
    have := deg_compl g.childMinimal F v
    rw [eq]
    omega)
  have pp := a (mem_insert_self ..)
  have qq := a (mem_insert_of_mem (mem_singleton_self ..))
  have rr := b (mem_insert_self ..)
  have ss := b (mem_insert_of_mem (mem_singleton_self ..))
  obtain ⟨w',_,hw'⟩ := extend_pairs (D := F) g hw (by rw [eq]; exact disjoint_sdiff)
    (mem_union_left _ pp) (mem_union_left _ rr) (mem_union_left _ qq) (mem_union_left _ ss)
    pq ps rq rs qs (by rw [e _ pp,e _ qq]; exact cp _ (by simp) _ (by simp))
    (by rw [e _ rr,e _ ss]; exact cr _ (by simp) _ (by simp))
    (fun v hv => ⟨full _ hv _ hq,full _ hv _ hs,full _ hv _ hp,full _ hv _ hr⟩)
  rw [eq,sdiff_union_of_subset (subset_univ F)] at hw'
  exact no_good g.childMinimal hw'

omit [Fintype V] [DecidableRel G.Adj] in
theorem miss_cross (f : G.CliqueFree 7) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (x : V) (hx : x ∈ A \ B) : ∃ y ∈ B \ A, ¬ G.Adj x y := by
  by_contra! n
  obtain ⟨xa,xb⟩ := mem_sdiff.mp hx
  refine f (insert x B) (b.insert fun y hy => ?_)
  by_cases ya : y ∈ A
  · exact a.isClique xa ya (by rintro rfl; contradiction)
  exact n _ (mem_sdiff.mpr ⟨hy,ya⟩)

omit [Fintype V] [DecidableRel G.Adj] in
theorem cross_pairs (f : G.CliqueFree 7) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (l : 2 ≤ (A \ B).card) :
    ∃ p ∈ A \ B, ∃ r ∈ A \ B, ∃ q ∈ B \ A, ∃ s ∈ B \ A,
      p ≠ r ∧ q ≠ s ∧ ¬ G.Adj p q ∧ ¬ G.Adj r s := by
  obtain ⟨p,hp,r,hr,ne⟩ := one_lt_card.mp l
  obtain ⟨q,hq,n⟩ := miss_cross f a b p hp
  obtain ⟨s,hs,m⟩ := miss_cross f a b r hr
  by_cases dif : q ≠ s
  · exact ⟨p,hp,r,hr,q,hq,s,hs,ne,dif,n,m⟩
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm] at h
  have := card_sdiff_add_card_inter A B
  have := a.card_eq
  have := b.card_eq
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((B \ A).erase q).card by
    rw [card_erase_of_mem hq]; omega)
  obtain ⟨wq,ww⟩ := mem_erase.mp hw
  obtain ⟨t,ht,d⟩ := miss_cross f b a w ww
  by_cases e : p = t
  · subst t
    exact ⟨p,hp,r,hr,w,ww,s,hs,ne,by grind,fun h => d h.symm,m⟩
  exact ⟨p,hp,t,ht,q,hq,w,ww,e,wq.symm,n,fun h => d h.symm⟩

theorem Minimum.overlap (g : Minimum G) (f : G.CliqueFree 7) : Overlap G := by
  intro A B a b h
  let F := A ∩ B
  let U := A ∪ B
  have full : ∀ v ∈ F, ∀ u ∈ U, u ≠ v → G.Adj v u := by
    intro v hv u hu ne
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    exact (mem_union.mp hu).elim (fun ua => a.isClique va ua ne.symm)
      (fun ub => b.isClique vb ub ne.symm)
  have fs : F ⊆ U := inter_subset_left.trans subset_union_left
  obtain ⟨v,va,vb⟩ := not_disjoint_iff.mp h
  have hv : v ∈ F := mem_inter.mpr ⟨va,vb⟩
  have e := (le_degIn_of_subset (G := G) (v := v) (erase_subset v U)
    (fun u hu => full v hv u (mem_erase.mp hu).2 (mem_erase.mp hu).1)).trans
      ((degIn_le_degree _ _).trans (g.degree_le v))
  rw [card_erase_of_mem (fs hv)] at e
  have c : U.card + F.card = A.card + B.card := card_union_add_card_inter ..
  rw [a.card_eq,b.card_eq] at c
  change 5 ≤ F.card
  by_contra! l
  have split : (A \ B).card + F.card = 6 :=
    (card_sdiff_add_card_inter A B).trans a.card_eq
  obtain ⟨p,hp,r,hr,q,hq,s,hs,pr,qs,n,m⟩ := cross_pairs f a b (by omega)
  have u : A \ B ⊆ U \ F := by intro x; simp [U,F]; tauto
  have w : B \ A ⊆ U \ F := by intro x; simp [U,F]; tauto
  have ne : ∀ x ∈ A \ B, ∀ y ∈ B \ A, x ≠ y := by
    rintro x hx _ hy rfl
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  refine forbid g f fs (by omega) ?_ ?_ (u hp) (w hq) (u hr) (w hs) n m
    (ne _ hp _ hq) pr (ne _ hp _ hs) (ne _ hr _ hq) qs (ne _ hr _ hs)
  · intro x hx
    rcases mem_union.mp hx with ha|hb
    · exact le_trans (show 5 ≤ degIn G A x by have := clique_deg a ha; omega)
        (degIn_mono subset_union_left _)
    · exact le_trans (show 5 ≤ degIn G B x by have := clique_deg b hb; omega)
        (degIn_mono subset_union_right _)
  · intro x hx y hy
    exact full x hx y (mem_sdiff.mp hy).1 (by rintro rfl; exact (mem_sdiff.mp hy).2 hx)

end BK9.Reverse

end

/-! ## Reverse.Ordinary -/

section
/-! Ordinary moves in the cases of no six-clique or several six-cliques. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P : Finset V} {y z : V} {X Y : Finset (Finset V)}

omit [DecidableRel G.Adj] in
theorem hits_all (a : A ⊆ J) (c : G.IsNClique 6 A) (h : y ∈ removable G J 5) :
    y ∈ A := by
  by_contra n
  have hm : A ⊆ J.erase y := fun v hv => mem_erase.mpr ⟨by grind,a hv⟩
  obtain ⟨w,r,t⟩ := (mem_removable.mp h).2
  have f : Set.MapsTo w A (range 5) := fun v hv => mem_range.mpr (r _ (hm hv))
  have i : Set.InjOn w A := by
    intro v hv u hu eq
    by_contra ne
    exact t v (hm hv) u (hm hu) (c.isClique hv hu ne) eq
  have := card_le_card_of_injOn w f i
  rw [card_range,c.card_eq] at this
  omega

omit [DecidableRel G.Adj] in
theorem six_size (a : G.IsNClique 6 A) (b : G.IsNClique 6 B) (ne : A ≠ B) :
    7 ≤ (A ∪ B).card := by
  by_contra! h
  have sa := eq_of_subset_of_card_le (subset_union_left (s₁ := A) (s₂ := B))
    (by rw [a.card_eq]; omega)
  have sb := eq_of_subset_of_card_le (subset_union_right (s₁ := A) (s₂ := B))
    (by rw [b.card_eq]; omega)
  exact ne (sa.trans sb.symm)

theorem cores (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (bad : ¬ ColOn G J 5)
    (hy : y ∈ removable G J 5) (d : ∀ v ∈ J, degIn G J v ≤ 6) :
    5 ≤ (A ∩ B).card ∧ y ∈ A ∩ B ∧ A ∩ B ⊆ removable G J 5 ∧
      ∀ v ∈ A ∩ B, degIn G J v = 6 ∧ anchors G J v ⊆ A ∪ B := by
  have ya := hits_all sa a hy
  have yb := hits_all sb b hy
  have l := ov A B a b (fun h => disjoint_left.mp h ya yb)
  have cap := six_removable bad hy (d _ (mem_removable.mp hy).1) sa a
  have notsub : ¬ A ⊆ B := fun h => ne (eq_of_subset_of_card_le h (by rw [a.card_eq,b.card_eq]))
  obtain ⟨x,xa,xb⟩ := not_subset.mp notsub
  have xn : x ∈ A \ removable G J 5 :=
    mem_sdiff.mpr ⟨xa,fun h => xb (hits_all sb b h)⟩
  refine ⟨l,mem_inter.mpr ⟨ya,yb⟩,?_,?_⟩
  · intro v hv
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    by_contra no
    exact xb ((card_le_one.mp cap _ (mem_sdiff.mpr ⟨va,no⟩) _ xn) ▸ vb)
  intro v hv
  obtain ⟨va,vb⟩ := mem_inter.mp hv
  have sub : (A ∪ B).erase v ⊆ anchors G J v := by
    intro u hu
    obtain ⟨h,hm⟩ := mem_erase.mp hu
    exact mem_anchors.mpr ⟨union_subset sa sb hm,(mem_union.mp hm).elim
      (fun e => a.isClique va e h.symm) (fun e => b.isClique vb e h.symm)⟩
  have lt : 6 ≤ ((A ∪ B).erase v).card := by
    rw [card_erase_of_mem (mem_union_left B va)]
    have := six_size a b ne
    omega
  have hi := d _ (sa va)
  have eq := eq_of_subset_of_card_le sub (hi.trans lt)
  exact ⟨hi.antisymm (lt.trans (card_le_card sub)),eq ▸ erase_subset ..⟩

omit [DecidableRel G.Adj] in
theorem clear_multi (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (hz : z ∈ A ∩ B)
    (n : Nodes G (J.erase z) X) : Disjoint (A ∪ B) (cut X) := by
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  apply disjoint_left.mpr
  intro v hv h
  obtain ⟨Q,q,vq⟩ := mem_biUnion.mp h
  obtain ⟨_,cq,K,k,u,t⟩ := n _ q
  have ab : Hit A B := fun e => disjoint_left.mp e za zb
  have ak : Hit A K := by
    rcases mem_union.mp hv with h|h
    · exact fun e => disjoint_left.mp e h (u vq)
    exact ov.parts A B K a b k ab (fun e => disjoint_left.mp e h (u vq))
  have bk := ov.parts B A K b a k (fun e => ab e.symm) ak
  have s : (A ∪ B).erase z ⊆ Q := by
    intro w hw
    obtain ⟨wz,m⟩ := mem_erase.mp hw
    have e := mem_erase.mpr ⟨wz,union_subset sa sb m⟩
    exact (mem_union.mp m).elim (fun p => t A a ak (mem_inter.mpr ⟨p,e⟩))
      (fun p => t B b bk (mem_inter.mpr ⟨p,e⟩))
  have := card_le_card s
  rw [cq.card_eq,card_erase_of_mem (mem_union_left B za)] at this
  have := six_size a b ne
  omega

variable [Fintype V]

theorem Kernel.swap (k : Kernel G J L) (ov : Overlap G) (m : Best G (J.erase y) X)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3) (hz : z ∈ highs G L) :
    Best G (J.erase z) X ∧ degIn G J y = 6 ∧ degIn G (cut X) y = 0 ∧
      degIn G (cut X) z = 0 := by
  obtain ⟨Y,n⟩ := marks_exists G (J.erase z)
  obtain ⟨r,e,f⟩ := k.full hz
  have dj := k.miss_marks (mem_highs.mp hz).1 n
  have yl := (mem_removable.mp (k.restrict (mem_removable.mpr ⟨hy,m.split.1.1⟩))).1
  have s := full_swap m.split hy h z r
  refine m.preserves hy (mem_removable.mp r).1 (k.deg _ hy) e s ov n
    (disjoint_left.mp dj yl) (miss_deg fun v hv g => ?_)
  exact disjoint_right.mp dj hv (f _ (mem_erase.mp (n.nodes.sub hv)).2 g)

theorem multi_swap (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (bad : ¬ ColOn G J 5)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3)
    (d : ∀ v ∈ J, degIn G J v ≤ 6) (m : Best G (J.erase y) X) :
    5 ≤ (A ∩ B).card ∧ y ∈ A ∩ B ∧ ∀ z ∈ A ∩ B,
      Best G (J.erase z) X ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0 := by
  obtain ⟨l,yi,t,p⟩ := cores ov a b sa sb ne bad (mem_removable.mpr ⟨hy,m.split.1.1⟩) d
  refine ⟨l,yi,fun v hv => ?_⟩
  obtain ⟨Y,n⟩ := marks_exists G (J.erase v)
  have dj := clear_multi ov a b sa sb ne hv n.nodes
  obtain ⟨e,u⟩ := p _ hv
  have h0 := miss_deg (G := G) (A := cut Y) (z := v) (fun w hw g =>
    disjoint_right.mp dj hw (u (mem_anchors.mpr ⟨(mem_erase.mp (n.nodes.sub hw)).2,g⟩)))
  have swap := full_swap m.split hy h v (t hv)
  have res := m.preserves hy (sa (mem_inter.mp hv).1) (d _ hy) e swap ov n
    (disjoint_left.mp dj (mem_union_left _ (mem_inter.mp yi).1)) h0
  exact ⟨res.1,e,res.2.2.2⟩
end BK9.Reverse

end

/-! ## Reverse.Menu -/

section
/-! A single exchange statement covering every local configuration.
The two sorts of ordinary menus are exactly those needed in B-006 §9. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L Q P E : Finset V} {y z : V} {X Y : Finset (Finset V)}

theorem UniqueSix.whole (a : UniqueSix G J Q) (ov : Overlap G) : Whole G J Q := by
  refine ⟨a,ov.parts,fun K c h x hx => ?_⟩
  obtain ⟨xk,xj⟩ := mem_inter.mp hx
  by_contra no
  have m := ov _ _ c a.six h
  have s := insert_subset xk (inter_subset_left (s₂ := Q))
  have he := card_le_card s
  rw [card_insert_of_notMem (by simp [no]),c.card_eq] at he
  have eq := eq_of_subset_of_card_le s (by
    rw [card_insert_of_notMem (by simp [no]),c.card_eq]; omega)
  have sub : K ⊆ J := eq ▸ insert_subset xj (inter_subset_right.trans a.sub)
  exact no ((a.uniq _ sub c) ▸ xk)

/-- Either a least lifting obstruction with its full set of highs,
or at least three members of one six-clique, including the omission. -/
def Menu (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (y : V) (E : Finset V) :=
  (∃ L, Kernel G J L ∧ E = highs G L) ∨
  ∃ Q ⊆ J, G.IsNClique 6 Q ∧ E ⊆ Q ∧ y ∈ E ∧ 3 ≤ E.card

theorem Menu.large (m : Menu G J y E) : 3 ≤ E.card := by
  rcases m with ⟨L,k,rfl⟩|⟨_,_,_,_,_,c⟩
  · exact k.high_count
  exact c

theorem Menu.sub (m : Menu G J y E) : E ⊆ J := by
  rcases m with ⟨L,k,rfl⟩|⟨_,s,_,u,_,_⟩
  · exact fun v hv => k.sub (mem_highs.mp hv).1
  exact u.trans s

variable [Fintype V]

structure Ordinary (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (y : V) (X : Finset (Finset V)) (E : Finset V) : Prop where
  menu : Menu G J y E
  full : degIn G J y = 6
  miss : degIn G (cut X) y = 0
  options : ∀ z ∈ E, Best G (J.erase z) X ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0

structure Marked (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (y : V) (X : Finset (Finset V)) (Q E : Finset V) (Z : Finset (Finset V)) : Prop where
  whole : Whole G J Q
  present : y ∈ Q
  others : Nodes G (J \ Q) Z
  marks : X = insert (Q.erase y) Z
  sub : E ⊆ Q
  self : y ∈ E
  many : 2 ≤ E.card
  alt : E = Q ∨ ∀ v ∈ E, degIn G J v = 6
  moves : ∀ v ∈ E, Best G (J.erase v) (insert (Q.erase v) Z)

theorem Best.moves (m : Best G (J.erase y) X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3) :
    (∃ E, Ordinary G J y X E) ∨ ∃ Q E Z, Marked G J y X Q E Z := by
  have ov := g.overlap f
  have bad := m.split.1.not_five g h
  have d : ∀ v ∈ insert y (J.erase y), degIn G (insert y (J.erase y)) v ≤ 6 :=
    fun _ hv => m.split.delta g h hv
  rw [insert_erase hy] at bad d
  have r := mem_removable.mpr ⟨hy,m.split.1.1⟩
  by_cases six : ∃ Q ⊆ J, G.IsNClique 6 Q
  · obtain ⟨Q,s,c⟩ := six
    have yq := hits_all s c r
    by_cases unique : ∀ R ⊆ J, G.IsNClique 6 R → R = Q
    · have col : ColOn G (J \ Q) 5 := m.split.1.1.mono (Whole.subErase yq)
      have a := UniqueSix.whole ⟨s,c,unique,d,col⟩ ov
      rcases a.moves m g yq h with ⟨Z,n,eq,E,t,e,l,u,w⟩ | ⟨_,E,t,e,l,w⟩
      · exact .inr ⟨Q,E,Z,a,yq,n,eq,t,e,l,u,w⟩
      exact .inl ⟨E,.inr ⟨Q,s,c,t,e,l⟩,(w y e).2.1,(w y e).2.2,w⟩
    push Not at unique
    obtain ⟨R,u,b,ne⟩ := unique
    obtain ⟨l,e,w⟩ := multi_swap ov b c u s ne bad hy h d m
    exact .inl ⟨R ∩ Q,.inr ⟨Q,s,c,inter_subset_right,e,by omega⟩,(w y e).2.1,(w y e).2.2,w⟩
  push Not at six
  obtain ⟨L,k⟩ := kernel_exists bad d ⟨y,r⟩ six
  obtain ⟨v,hv,_⟩ := k.high_fork
  have w := k.swap ov m hy h hv
  refine .inl ⟨highs G L,.inl ⟨L,k,rfl⟩,w.2.1,w.2.2.1,fun u hu => ?_⟩
  have l := k.swap ov m hy h hu
  exact ⟨l.1,(k.full hu).2.1,l.2.2.2⟩

end BK9.Reverse

end
