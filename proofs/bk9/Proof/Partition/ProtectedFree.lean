import Partition.Protected

/-! # A353 v2 V §2. Feasibility of the protected exchange -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H P R Q : Finset V} {x z y w : V}

/-- Either of two disjoint fours with mutual completions permits the release. -/
theorem mutual_permission (m : Reverse.Minimum G)
    (dis : Disjoint R P) (r : G.IsNClique 4 R) (p : G.IsNClique 4 P)
    (xr : x ∈ R) (wp : w ∈ P) (xp : Completes G P x) (wr : Completes G R w) :
    Permitted G (insert w R) x := by
  have five := r.insert wr
  have xm : x ∈ insert w R := mem_insert_of_mem xr
  intro u out cu
  by_contra miss
  have sep : Disjoint (P.erase w) ((insert w R).erase x ∪ {u,x}) := by
    apply disjoint_left.mpr
    intro v hv mem
    obtain ⟨ne,vp⟩ := mem_erase.mp hv
    rcases mem_union.mp mem with a | b
    · exact disjoint_right.mp dis vp ((mem_insert.mp (mem_erase.mp a).2).resolve_left ne)
    rcases mem_insert.mp b with rfl | eq
    · exact miss (xp _ vp).symm
    exact disjoint_right.mp dis vp ((mem_singleton.mp eq).symm ▸ xr)
  rw [pair_comm] at sep
  apply Tips.no_second_five m (five.erase_of_mem xm) (fun e : x = u => out (e ▸ xm))
    (fun e => miss e.symm) (fun _ hv => five.isClique xm (mem_erase.mp hv).2
      (mem_erase.mp hv).1.symm) cu
    (mem_erase.mpr ⟨(wr _ xr).ne,mem_insert_self _ _⟩) sep
  rw [insert_comm,insert_erase wp]
  exact p.insert xp

/-- A putative new four through neighbours of w meets the old one in exactly two rows. -/
theorem protected_overlap (free : Free G H) (dis : Disjoint H B)
    (bound : G.degree w ≤ 9) (rs : R ⊆ H) (ps : P ⊆ B)
    (r : G.IsNClique 4 R) (p : G.IsNClique 4 P) (xr : x ∈ R) (wp : w ∈ P)
    (wr : Completes G R w) (allow : Permitted G (insert w R) x)
    (qs : Q ⊆ anchors G (H.erase x) w) (q : G.IsNClique 4 Q) :
    (Q ∩ R).card = 2 ∧ (Q ∪ R).card = 6 := by
  have qh : Q ⊆ H.erase x := qs.trans (filter_subset _ _)
  have inc : Q ∪ R ⊆ anchors G H w :=
    union_subset (qs.trans (filter_subset_filter _ (erase_subset _ _)))
      (fun _ hv => mem_anchors.mpr ⟨rs hv,wr _ hv⟩)
  have hi : (Q ∪ R).card ≤ degIn G H w := card_le_card inc
  have limit := degIn_le_degree (G := G) (H ∪ B) w
  rw [degIn_union dis] at limit
  have lo := degIn_mono (G := G) ((erase_subset w P).trans ps) w
  rw [clique_deg p wp] at lo
  have size := card_union_add_card_inter Q R
  have sub : Q ∩ R ⊆ R.erase x := fun _ hv =>
    mem_erase.mpr ⟨(mem_erase.mp (qh (mem_inter.mp hv).1)).1,(mem_inter.mp hv).2⟩
  have strict : (Q ∩ R).card < (R.erase x).card := by
    by_contra! le
    have same := eq_of_subset_of_card_le sub le
    have sq : R.erase x ⊆ Q := same ▸ inter_subset_left
    obtain ⟨v,vq,vn⟩ := exists_mem_notMem_of_card_lt_card
      (show (R.erase x).card < Q.card by rw [card_erase_of_mem xr, r.card_eq,q.card_eq]; decide)
    obtain ⟨vh,adj⟩ := mem_anchors.mp (qs vq)
    have vr : v ∉ R := fun h => vn (mem_erase.mpr ⟨(mem_erase.mp vh).1,h⟩)
    have vx := allow v (fun h => vr ((mem_insert.mp h).resolve_left adj.ne.symm)) (by
      intro u hu
      obtain ⟨ne, um⟩ := mem_erase.mp hu
      rcases mem_insert.mp um with rfl | ur
      · exact adj.symm
      have uin := mem_erase.mpr (show u ≠ x ∧ u ∈ R from ⟨ne,ur⟩)
      exact q.isClique vq (sq uin) (fun e => vn (e.symm ▸ uin)))
    apply free _ (insert_subset (mem_erase.mp vh).2 rs)
    apply r.insert
    intro u hu
    by_cases eq : u = x
    · exact eq.symm ▸ vx
    exact q.isClique vq (sq (mem_erase.mpr ⟨eq,hu⟩)) (fun e => vr (e.symm ▸ hu))
  rw [card_erase_of_mem xr] at strict
  have := r.card_eq
  have := q.card_eq
  omega

variable {J : SimpleGraph V} [DecidableRel J.Adj] {W : Finset V}

theorem Witness.overlap_gain (crit : Witness G H J W) (h : Primary G H B)
    (bound : G.degree y ≤ 9) (qs : Q ⊆ H) (rs : R ⊆ W)
    (q : G.IsNClique 4 Q) (r : G.IsNClique 4 R) (six : (Q ∪ R).card = 6)
    (hy : y ∈ Q ∩ R) (hz : z ∈ Q ∩ R) (ne : y ≠ z) :
    cost G H = cost G (H.erase y) + 5 := by
  have adj (a : V) (ha : a ∈ Q ∩ R) (v : V) (hv : v ∈ Q ∪ R) (diff : a ≠ v) :
      G.Adj a v := by
    rcases mem_union.mp hv with hq | hr
    · exact q.isClique (mem_inter.mp ha).1 hq diff
    exact r.isClique (mem_inter.mp ha).2 hr diff
  have ym := mem_union_left R (mem_inter.mp hy).1
  apply crit.shared_gain h bound (rs (mem_inter.mp hy).2)
    ((erase_subset y (Q ∪ R)).trans (union_subset qs (rs.trans crit.sub)))
    (by rw [card_erase_of_mem ym, six]) (fun _ hv =>
      adj _ hy _ (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm)
  intro u hu
  have zw := rs (mem_inter.mp hz).2
  by_cases same : u = z
  · exact Or.inl (same.symm ▸ zw)
  exact Or.inr ⟨z,mem_erase.mpr ⟨ne.symm,zw⟩,(adj _ hz _ (mem_erase.mp hu).2 (Ne.symm same)).symm⟩

theorem Witness.protected_free (crit : Witness G H J W) (h : Primary G H B)
    (fill : Filled H B) (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (label : Recorded G H R z) (xr : x ∈ R) (wr : Completes G R w) :
    Free G (insert w (H.erase x)) := by
  have p := (crit.saturated h (m.degree_le _) hx high).2.2.2
  have ps : anchors G B x ⊆ B := filter_subset _ _
  have wp := (crit.protected_exit h fill m hx high label.sub label.four xr wr).1
  have allow := mutual_permission m (h.disj.mono label.sub ps) label.four p xr wp
    (fun _ hv => (mem_anchors.mp hv).2) wr
  by_contra no
  obtain ⟨Q,qs,q⟩ := four_of_activation (h.left.mono (erase_subset x H)) no
  obtain ⟨two,six⟩ := protected_overlap h.left h.disj (m.degree_le w) label.sub ps
    label.four p xr wp wr allow qs q
  have rs := crit.high_contacts h (m.degree_le _) hx high label.sub label.four xr
  have qh : Q ⊆ H.erase x := qs.trans (filter_subset _ _)
  have hit (u v : V) (hu : u ∈ Q ∩ R) (hv : v ∈ Q ∩ R) (diff : u ≠ v) :
      Completes G (insert x (anchors G B x)) u := by
    have ur := (mem_inter.mp hu).2
    have ux := (mem_erase.mp (qh (mem_inter.mp hu).1)).1
    have gain := crit.overlap_gain h (m.degree_le _) (qh.trans (erase_subset _ _)) rs
      q label.four six hu hv diff
    have key := h.opp_coincide m.degree_le (label.sub ur) gain ps p wp (wr _ ur).symm
    intro k hk
    rcases mem_insert.mp hk with rfl | kp
    · exact label.four.isClique ur xr ux
    rw [key] at kp
    exact (mem_anchors.mp kp).2
  obtain ⟨a,b,diff,pair⟩ := card_eq_two.mp two
  have ha : a ∈ Q ∩ R := by rw [pair]; simp
  have hb : b ∈ Q ∩ R := by rw [pair]; simp
  have five := p.insert (fun _ hv => (mem_anchors.mp hv).2)
  have all := (five.insert (hit a b ha hb diff)).insert (a := b) (by
    intro k hk
    rcases mem_insert.mp hk with rfl | kf
    · exact label.four.isClique (mem_inter.mp hb).2 (mem_inter.mp ha).2 diff.symm
    exact hit b a hb ha diff.symm k kf)
  exact label.nonlarge m xr ⟨_,all,by simp⟩

end BK9.V3.Partition
