import Partition.TipLabel

/-! # A353 v2 VI §4. An eligible nonlarge critical high has at least two alternatives -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] {x y b i : V} {K P : Finset V} {p q : Position V}

theorem missing_display (m : Reverse.Minimum G) (six : G.IsNClique 6 K)
    (five : G.IsNClique 5 P) (sub : P ⊆ K) (yp : y ∈ P)
    (out : b ∉ P) (hit : Completes G (P.erase y) b) (miss : ¬ G.Adj b y) :
    Tips.Display G (K.erase y) b y := by
  have yk := sub yp
  have bye : b ≠ y := fun e => out (e.symm ▸ yp)
  have bk : b ∉ K := fun h => miss (six.isClique h yk bye)
  refine ⟨fun _ u _ v => six.isClique (mem_erase.mp u).2 (mem_erase.mp v).2,
    by rw [card_erase_of_mem yk,six.card_eq]; decide,bye,miss,?_,
    fun _ h => six.isClique yk (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩
  intro v hv
  by_contra no
  have cap := BK9.F.three m six bk (mem_erase.mp hv).2 yk (mem_erase.mp hv).1 no miss
  have low : (P.erase y).card ≤ degIn G K b := card_le_card
    fun _ hu => mem_anchors.mpr ⟨sub (mem_erase.mp hu).2,hit _ hu⟩
  rw [card_erase_of_mem yp,five.card_eq] at low
  omega

variable [DecidableRel J.Adj] {W : Finset V}

theorem Witness.high_permission (w : Witness G q.H J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hx : x ∈ W) (high : 5 ≤ degIn J W x) (small : ¬ Large G x)
    (six : G.IsNClique 6 K) (xk : x ∈ K) (sub : anchors G q.B x ⊆ K)
    (hit : y ∈ anchors G q.B x) : Permitted G (insert x (anchors G q.B x)) y := by
  have g := t.stable m
  have h := g.primary.flip
  have fill := t.filled.flip
  obtain ⟨_,_,sat,four⟩ := w.saturated h (m.degree_le _) hx high
  let P := anchors G q.B x
  have xy := (mem_anchors.mp hit).2
  have xp : Completes G P x := fun _ hv => (mem_anchors.mp hv).2
  have five := four.insert xp
  have xh := w.sub hx
  have inc : insert x P ⊆ K := insert_subset xk sub
  have ym : y ∈ insert x P := mem_insert_of_mem hit
  intro b out see
  by_contra miss
  have d := missing_display m six five inc ym out see miss
  have xf : x ∈ K.erase y := mem_erase.mpr ⟨xy.ne,xk⟩
  have bx := d.left _ xf
  have bh := (t.filled b).resolve_left fun h =>
    out (mem_insert_of_mem (mem_anchors.mpr ⟨h,bx.symm⟩))
  have bw : b ∈ W := (mem_anchors.mp (show b ∈ anchors J W x by
    rw [sat]; exact mem_anchors.mpr ⟨bh,bx.symm⟩)).1
  have size : (K.erase y).card = 5 := by rw [card_erase_of_mem (sub hit),six.card_eq]
  have sb : ¬ Large G b := by
    intro big
    have sm : G.IsNClique 4 ((insert x P).erase y) := five.erase_of_mem ym
    exact small (big.five m (sm.insert see) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_erase.mpr ⟨xy.ne,mem_insert_self _ _⟩)))
  have two : (K.erase y ∩ q.H).card = 2 := by
    have eq : K.erase y ∩ q.H = K \ P := by
      ext v
      constructor
      · intro hv
        obtain ⟨vf,vh⟩ := mem_inter.mp hv
        exact mem_sdiff.mpr ⟨(mem_erase.mp vf).2,
          fun vp => disjoint_left.mp h.disj vh (mem_anchors.mp vp).1⟩
      intro hv
      obtain ⟨vk,vp⟩ := mem_sdiff.mp hv
      refine mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => vp (e.symm ▸ hit),vk⟩,?_⟩
      by_cases eq : x = v
      · exact eq ▸ xh
      exact (t.filled v).resolve_left fun vb => vp (mem_anchors.mpr ⟨vb,six.isClique xk vk eq⟩)
    rw [eq,card_sdiff_of_subset sub,six.card_eq,four.card_eq]
  obtain ⟨v,vk,vo⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x P).card < K.card by rw [five.card_eq,six.card_eq]; decide)
  have vc : Completes G P v := fun _ hv =>
    six.isClique vk (sub hv) (fun e => vo (e.symm ▸ mem_insert_of_mem hv))
  have count := w.isolated h fill m hx high vc (fun e => vo (e.symm ▸ mem_insert_self _ _))
  have many : (P.erase y).card ≤ degIn G P b := card_le_card fun _ hv =>
    mem_anchors.mpr ⟨(mem_erase.mp hv).2,d.left _ (erase_subset_erase _ sub hv)⟩
  rw [card_erase_of_mem hit,four.card_eq] at many
  exact w.no_partial m t bw (tip_eligible m d size sb two g.right) count four
    (fun full => miss (full _ hit)) (le_trans (by decide : 2 ≤ 4 - 1) many)

theorem Departure.high_two (d : Departure G q x) (m : Reverse.Minimum G)
    (t : Tied G p q) (high : High G q.H x) :
    2 ≤ (anchors G q.B x ∩ options G p q).card := by
  obtain ⟨J,W,w,hx,dJ,hi⟩ := high
  apply d.two m t.toChosen
  intro i z lab size y hit
  have six : G.IsNClique 6 (actual G p i) :=
    ⟨t.first.terminal.actual_clique m t.first.toReady i,size⟩
  obtain ⟨j,a⟩ := d.activation m t.toBest
  obtain ⟨u,other⟩ := a.label
  have same : i = j := ((t.stable m).left.same lab other hit hit).1
  subst j
  have xk := (a.reference m (d.delete m t.toBest).target).1
  exact w.high_permission m t hx hi d.small six xk (actual_in t.path lab) hit

end BK9.V3.Partition
