import HighSeven.Wall
import HighSeven.Chains

/-! ## Exchange.A.Radius -/

section
namespace V5.A.Radius
open Finset BK9 BK9.F BK9.Reverse BK9.MuleLists V5.C.Spectrum

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q D L X : Finset V} {c f : V → ℕ} {i j x : V}
    {d : ℕ} {A B : Finset ℕ}

def Open (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (d : ℕ) (i : V) : Prop :=
  ∀ v ∈ anchors G (univ \ Q) i, d ∉ seen G c (univ \ Q) v

omit [Fintype V] [DecidableRel G.Adj] in
theorem split (n : A.card ≤ 2) (m : B.card ≤ 2) :
    ∃ a b : ℕ, (A.erase a).card ≤ 1 ∧ (B.erase b).card ≤ 1 ∧
      Disjoint (A.erase a) (B.erase b) := by
  have step (S : Finset ℕ) (l : S.card ≤ 2) : ∃ a, (S.erase a).card ≤ 1 := by
    by_cases h : S.Nonempty
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,by rw [card_erase_of_mem ha]; omega⟩
    exact ⟨0,by rw [not_nonempty_iff_eq_empty.mp h]; simp⟩
  obtain ⟨a,l⟩ := step A n
  by_cases h : (A.erase a ∩ B).Nonempty
  · obtain ⟨b,k⟩ := h
    obtain ⟨ba,bb⟩ := mem_inter.mp k
    exact ⟨a,b,l,by rw [card_erase_of_mem bb]; omega,disjoint_left.mpr fun t ht u =>
      (mem_erase.mp u).1 (card_le_one.mp l _ ht _ ba)⟩
  obtain ⟨b,k⟩ := step B m
  exact ⟨a,b,l,k,disjoint_left.mpr fun t ht u => h ⟨t,mem_inter.mpr ⟨ht,(mem_erase.mp u).2⟩⟩⟩

theorem close (m : Minimum G) (q : G.IsNClique 8 Q) (gc : Good G c (univ \ Q))
    (dr : d < 8) (few : (hits G Q c d).card ≤ 4)
    (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j)
    (oi : Open G Q c d i) (oj : Open G Q c d j) :
    ∃ x ∈ anchors G (univ \ Q) i, ∃ y ∈ anchors G (univ \ Q) j, G.Adj x y := by
  by_contra! none
  let R := univ \ Q
  let A := seen G c R i
  let B := seen G c R j
  obtain ⟨a,b,la,lb,dis⟩ := split (width (g := c) m q iq) (width (g := c) m q jq)
  let U := (anchors G R i).filter fun v => c v = a
  let W := (anchors G R j).filter fun v => c v = b
  let f := fun v => if v ∈ U ∪ W then d else c v
  have ind : Indep G (U ∪ W) := by
    intro v hv w hw e
    rcases mem_union.mp hv with h|h <;> rcases mem_union.mp hw with k|k
    · exact gc.2 v (mem_anchors.mp (mem_filter.mp h).1).1 w (mem_anchors.mp (mem_filter.mp k).1).1
        e ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
    · exact none v (mem_filter.mp h).1 w (mem_filter.mp k).1 e
    · exact none w (mem_filter.mp k).1 v (mem_filter.mp h).1 e.symm
    exact gc.2 v (mem_anchors.mp (mem_filter.mp h).1).1 w (mem_anchors.mp (mem_filter.mp k).1).1
      e ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
  have free (v) (h : v ∈ U ∪ W) : d ∉ seen G c R v := (mem_union.mp h).elim
    (fun k => oi _ (mem_filter.mp k).1) (fun k => oj _ (mem_filter.mp k).1)
  have cf (v) (h : v ∈ U ∪ W) (w) (r : w ∈ R) (e : G.Adj v w) : f v ≠ f w := by
    rw [show f v = d from ite_eq_left h,show f w = c w from ite_eq_right fun a => ind _ h _ a e]
    exact fun k => free _ h (mem_seen.mpr ⟨_,r,e,k.symm⟩)
  have gf : Good G f R := by
    refine ⟨fun v hv => by unfold f; split; exact dr; exact gc.1 v hv,?_⟩
    intro v hv w hw e
    by_cases p : v ∈ U ∪ W
    · exact cf _ p _ hw e
    by_cases l : w ∈ U ∪ W
    · exact (cf _ l _ hv e.symm).symm
    simpa only [f,ite_eq_right p,ite_eq_right l] using gc.2 v hv w hw e
  have small : (hits G Q f d).card ≤ 6 := by
    have sub : hits G Q f d ⊆ insert i (insert j (hits G Q c d)) := by
      intro v hv
      obtain ⟨k,seen⟩ := mem_filter.mp hv
      obtain ⟨w,wr,e,wc⟩ := mem_seen.mp seen
      have same (t) (tq : t ∈ Q) (tw : w ∈ anchors G R t) : v = t := by_contra fun ne =>
        C.Binding.separate m q k tq ne (mem_anchors.mpr ⟨wr,e⟩) (mem_anchors.mp tw).2
      by_cases l : w ∈ U ∪ W
      · rcases mem_union.mp l with h|h
        · exact mem_insert.mpr (.inl (same _ iq (mem_filter.mp h).1))
        exact mem_insert_of_mem (mem_insert.mpr (.inl (same _ jq (mem_filter.mp h).1)))
      rw [show f w = c w from ite_eq_right l] at wc
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨k,mem_seen.mpr ⟨_,wr,e,wc⟩⟩))
    have := card_insert_le i (insert j (hits G Q c d))
    have := card_insert_le j (hits G Q c d)
    exact (card_le_card sub).trans (by omega)
  have old (t v r) (h : v ∈ seen G f R t) (vd : v ≠ d)
      (l : ∀ w ∈ anchors G R t, c w = r → w ∈ U ∪ W) : v ∈ (seen G c R t).erase r := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have no : w ∉ U ∪ W := fun m => vd (ite_eq_left m)
    rw [show f w = c w from ite_eq_right no]
    exact mem_erase.mpr ⟨fun e => no (l _ hw e),mem_image_of_mem _ hw⟩
  have left (v) (h : v ∈ seen G f R i) (vd : v ≠ d) :=
    old i v a h vd (fun _ k e => mem_union_left _ (mem_filter.mpr ⟨k,e⟩))
  have right (v) (h : v ∈ seen G f R j) (vd : v ≠ d) :=
    old j v b h vd (fun _ k e => mem_union_right _ (mem_filter.mpr ⟨k,e⟩))
  rcases common m q gf with ⟨v,h⟩|⟨v,w,ne,n⟩
  · have vd : v ≠ d := by rintro rfl; rw [h,q.card_eq] at small; contradiction
    exact disjoint_left.mp dis (left _ (mem_filter.mp (show i ∈ hits G Q f v by rwa [h])).2 vd)
      (right _ (mem_filter.mp (show j ∈ hits G Q f v by rwa [h])).2 vd)
  have vd : v ≠ d := by
    rintro rfl; exact (show ¬ 7 ≤ 6 by decide) (n.trans ((card_le_card inter_subset_left).trans small))
  have wd : w ≠ d := by
    rintro rfl; exact (show ¬ 7 ≤ 6 by decide) (n.trans ((card_le_card inter_subset_right).trans small))
  let S := hits G Q f v ∩ hits G Q f w
  have l : (Q \ S).card ≤ 1 := by
    unfold S
    rw [card_sdiff_of_subset (inter_subset_left.trans hit_sub),q.card_eq]; omega
  have im : i ∉ S := fun h => ne (card_le_one.mp la _
    (left _ (mem_filter.mp (mem_inter.mp h).1).2 vd) _
    (left _ (mem_filter.mp (mem_inter.mp h).2).2 wd))
  have jm : j ∉ S := fun h => ne (card_le_one.mp lb _
    (right _ (mem_filter.mp (mem_inter.mp h).1).2 vd) _
    (right _ (mem_filter.mp (mem_inter.mp h).2).2 wd))
  exact ij (card_le_one.mp l i (mem_sdiff.mpr ⟨iq,im⟩) j (mem_sdiff.mpr ⟨jq,jm⟩))

theorem three (m : Minimum G) (q : G.IsNClique 8 Q) (gc : Good G c (univ \ Q))
    (dr : d < 8) (few : (hits G Q c d).card ≤ 4)
    (ds : D ⊆ Q) (free : ∀ i ∈ D, Open G Q c d i) : D.card ≤ 3 := by
  have thin {v w} (h : v ∈ D) (t : w ∈ D) (ne : v ≠ w) : Fence.Thin G Q {v,w} := by
    obtain ⟨x,ix,y,jy,e⟩ := close m q gc dr few (ds h) (ds t) ne (free v h) (free w t)
    exact Fence.between m q (ds h) (ds t) ne ix jy e
  by_contra! big
  obtain ⟨T,s,n⟩ := exists_subset_card_eq big
  obtain ⟨v,w,x,y,vw,vx,vy,wx,wy,xy,e⟩ := card_eq_four.mp n
  have hv : v ∈ T := by rw [e]; simp
  have hw : w ∈ T := by rw [e]; simp
  have hx : x ∈ T := by rw [e]; simp
  have hy : y ∈ T := by rw [e]; simp
  exact Fence.Thin.meet m q (thin (s hv) (s hw) vw) (thin (s hx) (s hy) xy) (by
    rw [disjoint_left]; simp only [mem_insert,mem_singleton]; grind)

theorem critical (m : Minimum G) (q : G.IsNClique 8 Q)
    (ind : Indep G X) (few : (Q.filter fun i => 0 < degIn G X i).card ≤ 4)
    (ds : D ⊆ Q) (many : 4 ≤ D.card)
    (clear : ∀ i ∈ D, ∀ v ∈ anchors G (univ \ Q) i, degIn G X v = 0) :
    ∃ K ⊆ (univ \ Q) \ X, Crit G 7 K := by
  apply exists_crit
  rintro ⟨c,b,p⟩
  let f := fun v => if v ∈ X then 7 else c v
  have back (v) (hv : v ∈ univ \ Q) (n : v ∉ X) : f v < 7 := by
    rw [show f v = c v from ite_eq_right n]
    exact b v (mem_sdiff.mpr ⟨hv,n⟩)
  have live (v) (hv : v ∈ univ \ Q) (h : f v = 7) : v ∈ X := by_contra fun n => (back v hv n).ne h
  have good : Good G f (univ \ Q) := by
    constructor
    · intro v hv
      by_cases l : v ∈ X
      · rw [show f v = 7 from ite_eq_left l]; decide
      exact (back v hv l).trans (by decide)
    intro v hv w hw e h
    by_cases a : v ∈ X
    · exact ind _ a _ (live w hw (h.symm.trans (ite_eq_left a))) e
    by_cases l : w ∈ X
    · exact a (live v hv (h.trans (ite_eq_left l)))
    exact p _ (mem_sdiff.mpr ⟨hv,a⟩) _ (mem_sdiff.mpr ⟨hw,l⟩) e
      (by simpa only [f,ite_eq_right a,ite_eq_right l] using h)
  have sz : (hits G Q f 7).card ≤ 4 := by
    refine (card_le_card ?_).trans few
    intro v hv
    obtain ⟨i,h⟩ := mem_filter.mp hv
    obtain ⟨x,xr,e,l⟩ := mem_seen.mp h
    exact mem_filter.mpr ⟨i,degIn_pos_iff.mpr ⟨x,live _ xr l,e⟩⟩
  have ok (i) (h : i ∈ D) : Open G Q f 7 i := by
    intro v hv r
    obtain ⟨x,xr,e,l⟩ := mem_seen.mp r
    have n : 0 < degIn G X v := degIn_pos_iff.mpr ⟨x,live _ xr l,e⟩
    exact n.ne' (clear _ h _ hv)
  exact (show ¬ 4 ≤ 3 by decide) (many.trans (three m q good (by decide : 7 < 8) sz ds ok))

theorem outside (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ K ⊆ univ \ Q, Crit G 7 K := by
  obtain ⟨K,s,h⟩ := critical m q (X := ∅) (by intro v hv; simp at hv)
    (by simp [degIn,anchors]) (D := Q) Subset.rfl (by rw [q.card_eq]; decide) (by simp [degIn,anchors])
  exact ⟨K,s.trans sdiff_subset,h⟩

end V5.A.Radius

end

/-! ## Exchange.A.Absent -/

section
namespace V5.A.Absent
open Finset BK9 BK9.F BK9.Reverse BK9.MuleLists
open V5.C.Spectrum Seven

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q D T K : Finset V} {c f : V → ℕ} {a b x y i j : V}
    {d u : ℕ} {H : Finset ℕ}

def Miss (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (d : ℕ) : Prop :=
  ∀ i ∈ Q, d ∉ seen G c (univ \ Q) i

structure Side (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (d : ℕ) : Prop where
  good : Good G c (univ \ Q)
  run : d < 8
  miss : Miss G Q c d
  open' : ∀ i ∈ Q, Radius.Open G Q c d i

def move (c : V → ℕ) (d : ℕ) (T : Finset V) (v : V) := if v ∈ T then d else c v

theorem Side.change (s : Side G Q c d)
    (hit : ∀ x ∈ T, ∃ i ∈ Q, x ∈ anchors G (univ \ Q) i) (ind : Indep G T) :
    Good G (move c d T) (univ \ Q) ∧
    hits G Q (move c d T) d ⊆ T.biUnion (anchors G Q) := by
  have cross (x) (hx : x ∈ T) (y) (hy : y ∈ univ \ Q) (e : G.Adj x y) :
      move c d T x ≠ move c d T y := by
    obtain ⟨i,iq,ix⟩ := hit x hx
    simp only [move,ite_eq_left hx,ite_eq_right (show y ∉ T from fun h => ind _ hx _ h e)]
    exact fun r => s.open' i iq _ ix (mem_seen.mpr ⟨y,hy,e,r.symm⟩)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv
    unfold move; split
    · exact s.run
    exact s.good.1 v hv
  · intro v hv w hw e
    by_cases a : v ∈ T
    · exact cross _ a _ hw e
    by_cases b : w ∈ T
    · exact (cross _ b _ hv e.symm).symm
    simpa only [move,ite_eq_right a,ite_eq_right b] using s.good.2 v hv w hw e
  intro i hi
  obtain ⟨iq,k⟩ := mem_filter.mp hi
  obtain ⟨v,vr,e,l⟩ := mem_seen.mp k
  by_cases vt : v ∈ T
  · exact mem_biUnion.mpr ⟨v,vt,mem_anchors.mpr ⟨iq,e.symm⟩⟩
  simp only [move,ite_eq_right vt] at l
  exact (s.miss _ iq (mem_seen.mpr ⟨_,vr,e,l⟩)).elim

theorem old (h : u ∈ seen G (move c d T) (univ \ Q) i) (n : u ≠ d) :
    ∃ v ∈ anchors G (univ \ Q) i, v ∉ T ∧ c v = u := by
  obtain ⟨v,hv,l⟩ := mem_image.mp h
  have no : v ∉ T := fun m => n (l.symm.trans (ite_eq_left m))
  exact ⟨v,hv,no,(ite_eq_right no : move c d T v = c v).symm.trans l⟩

theorem keep (h : u ∈ seen G (move c d T) (univ \ Q) i) (n : u ≠ d) :
    u ∈ seen G c (univ \ Q) i := by
  obtain ⟨v,hv,_,k⟩ := old h n
  exact mem_image.mpr ⟨v,hv,k⟩

theorem lost (s : Side G Q c d) (iq : i ∈ Q) (ix : x ∈ anchors G (univ \ Q) i)
    (inj : Set.InjOn c (anchors G (univ \ Q) i : Set V)) (xt : x ∈ T) :
    c x ∉ seen G (move c d T) (univ \ Q) i := by
  intro h
  obtain ⟨v,hv,n,k⟩ := old h (fun e => s.miss _ iq (mem_image.mpr ⟨x,ix,e⟩))
  exact n ((inj hv ix k).symm ▸ xt)

theorem inj (m : Minimum G) (q : G.IsNClique 7 Q) (iq : i ∈ Q)
    (n : H.card = 3) (eq : seen G c (univ \ Q) i = H) :
    Set.InjOn c (anchors G (univ \ Q) i : Set V) := by
  apply injOn_of_card_image_eq
  change (seen G c (univ \ Q) i).card = _
  exact le_antisymm card_image_le ((Seven.width m q iq).trans (by rw [eq,n]))

theorem twin (m : Minimum G) (q : G.IsNClique 7 Q) (p : Pure G Q) (s : Side G Q c d)
    (iq : i ∈ Q) (ix : x ∈ anchors G (univ \ Q) i) :
    (∃ u v, u ≠ v ∧ hits G Q (move c d {x}) u = Q ∧ hits G Q (move c d {x}) v = Q) ∨
    ∃ D ⊆ Q, D.card = 6 ∧ i ∉ D ∧ ∃ H : Finset ℕ, H.card = 3 ∧
      ∀ j ∈ D, seen G c (univ \ Q) j = H := by
  obtain ⟨g,h⟩ := s.change (T := {x}) (fun v hv => by
    rw [mem_singleton.mp hv]; exact ⟨i,iq,ix⟩)
    (fun v hv w hw e => e.ne ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm))
  rw [singleton_biUnion] at h
  have k := (card_le_card h).trans (p _ (mem_sdiff.mp (mem_anchors.mp ix).1).2)
  rcases trend m q g with a|⟨D,ds,dn,H,n,all⟩
  · exact .inl a
  have off : d ∉ H := by
    intro dh
    have sub : D ⊆ hits G Q (move c d {x}) d := fun v hv =>
      mem_filter.mpr ⟨ds hv,by rw [all _ hv]; exact dh⟩
    have := card_le_card sub
    omega
  right
  refine ⟨D,ds,dn,?_,H,n,?_⟩
  · intro hi
    apply off
    rw [← all i hi]
    exact mem_image.mpr ⟨_,ix,ite_eq_left (mem_singleton_self _)⟩
  intro j hj
  apply Eq.symm
  apply eq_of_subset_of_card_le _ ((card_image_le.trans (Seven.width m q (ds hj))).trans n.ge)
  intro t ht
  exact keep (by rw [all j hj]; exact ht : t ∈ seen G (move c d {x}) (univ \ Q) j)
    (fun e => off (e ▸ ht))

theorem Side.exact' (s : Side G Q c d) (m : Minimum G) (q : G.IsNClique 7 Q)
    (p : Pure G Q) : Exact G Q c := by
  have diff (x) {i : V} (_iq : i ∈ Q) (ix : x ∈ anchors G (univ \ Q) i)
      (t) (ht : hits G Q (move c d {x}) t = Q) : t ≠ d ∧ hits G Q c t = Q := by
    have td : t ≠ d := by
      rintro rfl
      have sub : Q ⊆ anchors G Q x := by
        intro j jq
        obtain ⟨z,hz,zv⟩ := mem_image.mp (mem_filter.mp
          (show j ∈ hits G Q (move c t {x}) t by rwa [ht])).2
        have eq : z = x := by
          by_contra n
          have a : move c t {x} z = c z := ite_eq_right (fun h => n (mem_singleton.mp h))
          exact s.miss _ jq (mem_image.mpr ⟨z,hz,a.symm.trans zv⟩)
        exact mem_anchors.mpr ⟨jq,eq ▸ (mem_anchors.mp hz).2.symm⟩
      have k := (card_le_card sub).trans (p _ (mem_sdiff.mp (mem_anchors.mp ix).1).2)
      rw [q.card_eq] at k; contradiction
    refine ⟨td,Subset.antisymm hit_sub ?_⟩
    intro j jq
    exact mem_filter.mpr ⟨jq,keep (mem_filter.mp
      (show j ∈ hits G Q (move c d {x}) t by rwa [ht])).2 td⟩
  by_contra neg
  have no : ¬ ∃ D ⊆ Q, D.card = 6 ∧ ∃ H : Finset ℕ, H.card = 3 ∧
      ∀ i ∈ D, seen G c (univ \ Q) i = H := by
    rintro ⟨D,ds,dn,H,n,all⟩
    obtain ⟨j,jq,jd⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < Q.card by rw [dn,q.card_eq]; decide)
    have eq := eq_of_subset_of_card_le (insert_subset jq ds)
      (by rw [q.card_eq,card_insert_of_notMem jd,dn])
    obtain ⟨a,ah,aj⟩ := not_subset.mp (show ¬ H ⊆ seen G c (univ \ Q) j by
      intro sub
      apply neg
      refine ⟨H,n,?_⟩
      intro i hi
      rw [← eq] at hi
      rcases mem_insert.mp hi with rfl|id'
      · exact eq_of_subset_of_card_le sub
          (by rw [n]; exact card_image_le.trans (Seven.width m q jq)) |>.symm
      exact all _ id')
    obtain ⟨b,bh,ba⟩ := exists_mem_ne (show 1 < H.card by omega) a
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨w,hw,cw⟩ := mem_image.mp (show b ∈ seen G c (univ \ Q) k by rw [all _ hk]; exact bh)
    rcases twin m q p s (ds hk) hw with ⟨r,t,rt,hr,ht⟩|⟨E,es,en,kn,F,_,rows⟩
    · have sub (z) (hz : hits G Q (move c d {w}) z = Q) : z ∈ (H.erase a).erase b := by
        have l := diff w (ds hk) hw z hz
        have m' := (mem_filter.mp (show k ∈ hits G Q c z by rw [l.2]; exact ds hk)).2
        rw [all _ hk] at m'
        have zn : z ≠ a := by
          rintro rfl
          exact aj (mem_filter.mp (show j ∈ hits G Q c z by rw [l.2]; exact jq)).2
        have zb : z ≠ b := by
          intro e
          have z' := (mem_filter.mp (show k ∈ hits G Q (move c d {w}) z by rw [hz]; exact ds hk)).2
          exact lost s (ds hk) hw (inj m q (ds hk) n (all _ hk)) (mem_singleton_self _)
            (by rwa [cw,← e])
        exact mem_erase.mpr ⟨zb,mem_erase.mpr ⟨zn,m'⟩⟩
      exact rt (card_le_one.mp (show ((H.erase a).erase b).card ≤ 1 by
        rw [card_erase_of_mem (mem_erase.mpr ⟨ba,bh⟩),card_erase_of_mem ah,n]) _ (sub r hr) _ (sub t ht))
    have := card_union_add_card_inter D E
    have := card_le_card (union_subset ds es)
    have := q.card_eq
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (D ∩ E).card by omega)
    have fe := (rows _ (mem_inter.mp hw).2).symm.trans (all _ (mem_inter.mp hw).1)
    have je : j ∈ E := by
      have e := eq_of_subset_of_card_le (insert_subset (ds hk) es)
        (by rw [card_insert_of_notMem kn,en,q.card_eq])
      exact (mem_insert.mp (show j ∈ insert k E by rwa [e])).resolve_left (fun l => jd (l.symm ▸ hk))
    exact aj (by rw [rows _ je,fe]; exact ah)
  obtain ⟨a,b,ab,ha,hb⟩ := (trend m q s.good).resolve_right no
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < Q.card by rw [q.card_eq]; decide)
  have atK (t) (h : hits G Q c t = Q) :=
    (mem_filter.mp (show k ∈ hits G Q c t by rwa [h])).2
  obtain ⟨u,hu,x,hx,cx,un⟩ : ∃ u, (u = a ∨ u = b) ∧ Single G Q c u k := by
    rcases Seven.single m q hk ab (atK a ha) (atK b hb) with l|l
    · exact ⟨a,.inl rfl,l⟩
    exact ⟨b,.inr rfl,l⟩
  obtain ⟨v,w,vw,hv,hw⟩ := (twin m q p s hk hx).resolve_right
    (fun ⟨D,ds,dn,_,z⟩ => no ⟨D,ds,dn,z⟩)
  have small (t) (h : hits G Q (move c d {x}) t = Q) : t ∈ ({a,b} : Finset ℕ).erase u := by
    obtain ⟨td,ht⟩ := diff x hk hx t h
    have tu : t ≠ u := by
      rintro rfl
      have l := (mem_filter.mp (show k ∈ hits G Q (move c d {x}) t by rwa [h])).2
      obtain ⟨y,hy,n,cy⟩ := old l td
      exact un _ hy (fun e => n (mem_singleton.mpr e)) cy
    refine mem_erase.mpr ⟨tu,?_⟩
    by_contra off
    simp only [mem_insert,mem_singleton,not_or] at off
    have sz : ({t,a,b} : Finset ℕ).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,off.1,off.2,ab,rfl⟩
    apply neg
    refine ⟨_,sz,?_⟩
    intro i hi
    have hit (z) (r : hits G Q c z = Q) := (mem_filter.mp (show i ∈ hits G Q c z by rwa [r])).2
    exact (eq_of_subset_of_card_le (insert_subset (hit t ht)
      (insert_subset (hit a ha) (singleton_subset_iff.mpr (hit b hb))))
      ((card_image_le.trans (Seven.width m q hi)).trans sz.ge)).symm
  exact vw (card_le_one.mp (show (({a,b} : Finset ℕ).erase u).card ≤ 1 by
    rw [card_erase_of_mem (by simp [hu]),card_pair ab]) _ (small v hv) _ (small w hw))

theorem cross (m : Minimum G) (q : G.IsNClique 7 Q) (p : Pure G Q) (s : Side G Q c d)
    (iq : i ∈ Q) (ix : x ∈ anchors G (univ \ Q) i)
    (jq : j ∈ Q) (jy : y ∈ anchors G (univ \ Q) j)
    (ij : i ≠ j) (ne : c x ≠ c y) : G.Adj x y := by
  by_contra n
  obtain ⟨H,hn,all⟩ := s.exact' m q p
  let T : Finset V := {x,y}
  obtain ⟨good,sub⟩ := s.change (T := T) (by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact ⟨_,iq,ix⟩
    rw [mem_singleton.mp h]
    exact ⟨_,jq,jy⟩)
    (by
      intro v hv w hw e
      simp only [T,mem_insert,mem_singleton] at hv hw
      rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
      · exact e.ne rfl
      · exact n e
      · exact n e.symm
      · exact e.ne rfl)
  let f := move c d T
  have sx : (anchors G Q x).card ≤ 3 := p _ (mem_sdiff.mp (mem_anchors.mp ix).1).2
  have sy : (anchors G Q y).card ≤ 3 := p _ (mem_sdiff.mp (mem_anchors.mp jy).1).2
  have un : hits G Q f d ⊆ anchors G Q x ∪ anchors G Q y := by simpa [T] using sub
  have xh : c x ∈ H := by rw [← all i iq]; exact mem_image_of_mem c ix
  have yh : c y ∈ H := by rw [← all j jq]; exact mem_image_of_mem c jy
  have one : ((H.erase (c x)).erase (c y)).card ≤ 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,yh⟩),card_erase_of_mem xh,hn]
  have xt : x ∈ T := by simp [T]
  have yt : y ∈ T := by simp [T]
  have lose (v w) (vq : v ∈ Q) (vw : G.Adj v w) (wt : w ∈ T) :
      c w ∉ seen G f (univ \ Q) v := by
    have wr : w ∈ univ \ Q := by
      simp only [T,mem_insert,mem_singleton] at wt
      rcases wt with rfl|rfl
      · exact (mem_anchors.mp ix).1
      exact (mem_anchors.mp jy).1
    exact lost s vq (mem_anchors.mpr ⟨wr,vw⟩) (inj m q vq hn (all _ vq)) wt
  have oldH (v) (vq : v ∈ Q) (t) (h : t ∈ seen G f (univ \ Q) v) (td : t ≠ d) : t ∈ H := by
    rw [← all v vq]
    exact keep h td
  rcases trend m q good with ⟨a,b,ab,ha,hb⟩|⟨D,ds,dn,B,bn,rows⟩
  · have low (t) (h : hits G Q f t = Q) : t ∈ (H.erase (c x)).erase (c y) := by
      have td : t ≠ d := by
        rintro rfl
        have k := (card_le_card un).trans ((card_union_le ..).trans (Nat.add_le_add sx sy))
        rw [h,q.card_eq] at k; contradiction
      have hit (v) (vq : v ∈ Q) := (mem_filter.mp (show v ∈ hits G Q f t by rwa [h])).2
      exact mem_erase.mpr ⟨fun e => lose j y jq (mem_anchors.mp jy).2 yt (e ▸ hit _ jq),
        mem_erase.mpr ⟨fun e => lose i x iq (mem_anchors.mp ix).2 xt (e ▸ hit _ iq),
          oldH i iq _ (hit _ iq) td⟩⟩
    exact ab (card_le_one.mp one _ (low a ha) _ (low b hb))
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by omega)
  have get (w) (hw : w ∈ D) (t) (ht : t ∈ B) : t ∈ seen G f (univ \ Q) w := by
    rw [rows _ hw]; exact ht
  by_cases bd : d ∈ B
  · have z : D ⊆ anchors G Q x ∪ anchors G Q y := fun w hw =>
      un (mem_filter.mpr ⟨ds hw,get _ hw _ bd⟩)
    obtain ⟨l,ld,ly⟩ := exists_mem_notMem_of_card_lt_card (show (anchors G Q y).card < D.card by omega)
    obtain ⟨k,kd,kx⟩ := exists_mem_notMem_of_card_lt_card (show (anchors G Q x).card < D.card by omega)
    have xl := (mem_anchors.mp ((mem_union.mp (z ld)).resolve_right ly)).2
    have yk := (mem_anchors.mp ((mem_union.mp (z kd)).resolve_left kx)).2
    have sb : B.erase d ⊆ (H.erase (c x)).erase (c y) := by
      intro t ht
      obtain ⟨td,tb⟩ := mem_erase.mp ht
      exact mem_erase.mpr ⟨fun e => lose _ _ (ds kd) yk.symm yt (e ▸ get _ kd _ tb),
        mem_erase.mpr ⟨fun e => lose _ _ (ds ld) xl.symm xt (e ▸ get _ ld _ tb),
          oldH v (ds hv) t (get v hv t tb) td⟩⟩
    have k := (card_le_card sb).trans one
    rw [card_erase_of_mem bd,bn] at k; contradiction
  have e : B = H := eq_of_subset_of_card_le
    (fun t ht => oldH v (ds hv) t (get _ hv _ ht) (fun l => bd (l ▸ ht))) (by rw [bn,hn])
  have small : (Q \ D).card ≤ 1 := by rw [card_sdiff_of_subset ds,dn,q.card_eq]
  exact ij (card_le_one.mp small i (mem_sdiff.mpr ⟨iq,fun h =>
    lose _ _ iq (mem_anchors.mp ix).2 xt (get _ h _ (by rwa [e]))⟩)
    j (mem_sdiff.mpr ⟨jq,fun h =>
    lose _ _ jq (mem_anchors.mp jy).2 yt (get _ h _ (by rwa [e]))⟩))

theorem side (c : V → ℕ) (b : ∀ v ∈ univ \ Q, c v < 7)
    (e : ∀ x ∈ univ \ Q, ∀ y ∈ univ \ Q, G.Adj x y → c x ≠ c y) :
    Side G Q c 7 := by
  refine ⟨⟨fun v hv => (b v hv).trans (by decide),e⟩,by decide,?_,?_⟩
  · intro i _ h
    obtain ⟨x,hx,_,l⟩ := mem_seen.mp h
    exact (b _ hx).ne l
  intro i _ x _ h
  obtain ⟨w,hw,_,l⟩ := mem_seen.mp h
  exact (b _ hw).ne l

theorem fixed (m : Minimum G) (q : G.IsNClique 7 Q) (p : Pure G Q)
    (s : Side G Q c 7) (bd : ∀ v ∈ univ \ Q, c v < 7)
    (iq : i ∈ Q) (ix : x ∈ anchors G (univ \ Q) i)
    (all : ∀ v ∈ Q, seen G c (univ \ Q) v = H) :
    range 7 \ H ⊆ seen G c (univ \ Q) x := by
  intro u hu
  obtain ⟨ur,un⟩ := mem_sdiff.mp hu
  obtain ⟨xr,e⟩ := mem_anchors.mp ix
  by_contra miss
  let f := Function.update c x u
  have good : Good G f (univ \ Q) := by
    have h := extend_one (s.good.mono (erase_subset x _)) (notMem_erase x _)
      ((mem_range.mp ur).trans (by decide : 7 < 8)) (by
        intro l
        obtain ⟨w,hw,a,rfl⟩ := mem_seen.mp l
        exact miss (mem_seen.mpr ⟨w,(mem_erase.mp hw).2,a,rfl⟩))
    rwa [insert_erase xr] at h
  have b (v) (hv : v ∈ univ \ Q) : f v < 7 := by
    by_cases ne : v = x
    · subst v; simpa [f] using mem_range.mp ur
    rw [show f v = c v from Function.update_of_ne ne ..]
    exact bd _ hv
  obtain ⟨B,_,k⟩ := (side f b good.2).exact' m q p
  have a : u ∈ B := by
    rw [← k _ iq]
    exact mem_image.mpr ⟨_,ix,Function.update_self ..⟩
  have sub : Q ⊆ anchors G Q x := by
    intro v hv
    obtain ⟨w,hw,r⟩ := mem_image.mp (show u ∈ seen G f (univ \ Q) v by rwa [k _ hv])
    by_cases ne : w = x
    · subst w
      exact mem_anchors.mpr ⟨hv,(mem_anchors.mp hw).2.symm⟩
    rw [show f w = c w from Function.update_of_ne ne ..] at r
    exact (un (by rw [← all _ hv]; exact mem_image.mpr ⟨_,hw,r⟩)).elim
  have l := (card_le_card sub).trans (p _ (mem_sdiff.mp xr).2)
  rw [q.card_eq] at l; contradiction

theorem many (m : Minimum G) (q : G.IsNClique 7 Q) (p : Pure G Q)
    (s : Side G Q c 7) (bd : ∀ v ∈ univ \ Q, c v < 7)
    (iq : i ∈ Q) (ix : x ∈ anchors G (univ \ Q) i)
    {k : ℕ} (l : ∀ j ∈ Q, ∀ y ∈ anchors G (univ \ Q) j, degIn G Q y ≤ k) :
    ∃ r t : ℕ, 6 ≤ k * r ∧ 6 ≤ k * t ∧ r + t + 4 + degIn G Q x ≤ 9 := by
  obtain ⟨H,n,all⟩ := s.exact' m q p
  have hr : H ⊆ range 7 := by
    intro a ha
    rw [← all _ iq] at ha
    obtain ⟨y,hy,_,rfl⟩ := mem_seen.mp ha
    exact mem_range.mpr (bd y hy)
  let R := univ \ Q
  let N := anchors G R x
  let A := fun a => N.filter fun y => c y = a
  let W := N.filter fun y => c y ∉ H
  have wx : 4 ≤ W.card := by
    have sub : range 7 \ H ⊆ W.image c := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (fixed m q p s bd iq ix all ha)
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,(mem_sdiff.mp ha).2⟩,rfl⟩
    have b := (card_le_card sub).trans card_image_le
    rw [card_sdiff_of_subset hr,card_range,n] at b
    exact b
  have cx : c x ∈ H := by rw [← all i iq]; exact mem_image_of_mem c ix
  have sz : (H.erase (c x)).card = 2 := by rw [card_erase_of_mem cx,n]
  obtain ⟨a,b,ne,h⟩ := card_eq_two.mp sz
  have ax : a ∈ H.erase (c x) := by rw [h]; simp
  have bx : b ∈ H.erase (c x) := by rw [h]; simp
  have lower (v) (hv : v ∈ H.erase (c x)) : 6 ≤ k * (A v).card := by
    let S := (A v).filter fun y => degIn G Q y ≤ k
    have sub : Q.erase i ⊆ S.biUnion (anchors G Q) := by
      intro j hj
      obtain ⟨ji,jq⟩ := mem_erase.mp hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (show v ∈ seen G c R j by
        rw [all _ jq]; exact (mem_erase.mp hv).2)
      have xy := cross m q p s iq ix jq hy ji.symm (mem_erase.mp hv).1.symm
      exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_anchors.mpr ⟨(mem_anchors.mp hy).1,xy⟩,rfl⟩,l _ jq _ hy⟩,
        mem_anchors.mpr ⟨jq,(mem_anchors.mp hy).2.symm⟩⟩
    have a := (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum (g := fun _ => k) (fun v hv => (mem_filter.mp hv).2)))
    rw [card_erase_of_mem iq,q.card_eq,sum_const,smul_eq_mul,mul_comm] at a
    exact a.trans (Nat.mul_le_mul_left _ (card_filter_le ..))
  have d : Disjoint (A a) (A b) := disjoint_left.mpr fun v l r =>
    ne ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2)
  have e : Disjoint (A a ∪ A b) W := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    apply (mem_filter.mp hw).2
    rcases mem_union.mp hv with z|z
    · rw [(mem_filter.mp z).2]; exact (mem_erase.mp ax).2
    rw [(mem_filter.mp z).2]; exact (mem_erase.mp bx).2
  have cnt := card_le_card (show A a ∪ A b ∪ W ⊆ N from
    union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..))
  rw [card_union_of_disjoint e,card_union_of_disjoint d] at cnt
  have cap : N.card + degIn G Q x ≤ 9 := MuleLemmas.deg_compl m.childMinimal Q x
  exact ⟨_,_,lower a ax,lower b bx,by omega⟩

theorem pureOutside (m : Minimum G) (q : G.IsNClique 7 Q) (p : Pure G Q) :
    ¬ ColOn G (univ \ Q) 7 := by
  rintro ⟨c,b,e⟩
  have s := side c b e
  have l (i) (iq : i ∈ Q) (x) (ix : x ∈ anchors G (univ \ Q) i) : degIn G Q x ≤ 1 := by
    obtain ⟨r,t,u,v,k⟩ := many m q p s b iq ix (k := 3)
      (fun _ _ _ h => p _ (mem_sdiff.mp (mem_anchors.mp h).1).2)
    omega
  obtain ⟨H,n,h⟩ := s.exact' m q p
  obtain ⟨i,iq⟩ := card_pos.mp (show 0 < Q.card by rw [q.card_eq]; decide)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
  rw [← h _ iq] at ha
  obtain ⟨x,ix,_⟩ := mem_image.mp ha
  obtain ⟨r,t,u,v,k⟩ := many m q p s b iq ix l
  omega

theorem nearOutside (m : Minimum G) (h : Near G K a b) :
    ¬ ColOn G (F.rest K a b) 7 := by
  rintro ⟨c,bd,e⟩
  have good : Good G c (F.rest K a b) :=
    ⟨fun v hv => (bd v hv).trans (by decide),e⟩
  obtain ⟨B,n,k⟩ := h.rows m good
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by rw [h.core.card_eq]; decide)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.card by omega)
  rw [← k i hi] at hu
  obtain ⟨x,hx,ix,_⟩ := mem_seen.mp hu
  have g := extend_one (good.mono (erase_subset x _)) (notMem_erase x _) (by decide : 7 < 8) (by
    intro t
    obtain ⟨v,hv,_,l⟩ := mem_seen.mp t
    exact (bd _ (mem_erase.mp hv).2).ne l)
  rw [insert_erase hx] at g
  obtain ⟨D,_,all⟩ := h.rows m g
  have seven : 7 ∈ D := by
    rw [← all _ hi]
    exact mem_seen.mpr ⟨_,hx,ix,Function.update_self ..⟩
  have sub : K ⊆ anchors G K x := by
    intro v hv
    have a := seven
    rw [← all v hv] at a
    obtain ⟨w,hw,vw,eq⟩ := mem_seen.mp a
    by_cases ne : w = x
    · subst w; exact mem_anchors.mpr ⟨hv,vw.symm⟩
    rw [Function.update_of_ne ne] at eq
    exact ((bd _ hw).ne eq).elim
  have six : 6 ≤ degIn G K x := h.core.card_eq ▸ card_le_card sub
  rcases Fork.narrow m h hx with l|l
  · have := (degIn_mono (G := G) ((subset_insert b K).trans (subset_insert a _)) x).trans l
    omega
  omega

theorem seven (m : Minimum G) (q : G.IsNClique 7 Q) :
    ¬ ColOn G (univ \ Q) 7 := by
  by_cases p : Pure G Q
  · exact pureOutside m q p
  unfold BK9.F.Pure at p
  push Not at p
  obtain ⟨y,hy,d⟩ := p
  by_cases all : ∀ v ∈ Q, G.Adj y v
  · obtain ⟨L,s,h⟩ := Radius.outside m (q.insert all)
    exact fun r => h.1 (r.mono (s.trans (sdiff_subset_sdiff Subset.rfl (subset_insert ..))))
  push Not at all
  obtain ⟨x,hx,nx⟩ := all
  have u : Near G (Q.erase x) x y := by
    refine ⟨⟨?_,by rw [card_erase_of_mem hx,q.card_eq]⟩,fun e => nx e.symm,
      fun e => hy (e ▸ hx),?_⟩
    · exact fun _ i _ j => q.isClique (mem_erase.mp i).2 (mem_erase.mp j).2
    intro v hv
    obtain ⟨ne,vq⟩ := mem_erase.mp hv
    exact ⟨q.isClique hx vq ne.symm,by_contra fun n => ne (two_misses m q hy d vq hx n nx)⟩
  intro r
  apply nearOutside m u
  refine r.mono ?_
  intro v hv
  simp only [F.rest,mem_sdiff,mem_erase,mem_insert,mem_singleton] at hv ⊢
  tauto

theorem outside (m : Minimum G) (q : G.IsNClique 7 Q) :
    ∃ L ⊆ univ \ Q, Crit G 7 L := exists_crit _ (seven m q)

theorem minimum (m : Minimum G) :
    ∃ Q L, G.IsNClique 7 Q ∧ Disjoint Q L ∧ Crit G 7 L := by
  obtain ⟨Q,q⟩ := minimum_seven m
  obtain ⟨L,s,h⟩ := outside m q
  exact ⟨Q,L,q,disjoint_right.mpr fun _ i => (mem_sdiff.mp (s i)).2,h⟩

end V5.A.Absent

end

/-! ## Exchange.C.Push -/

section
namespace V5.C.Push

open Finset BK9 BK9.K6Free BK9.Reverse BK9.F BK9.MuleLists V5.C.Wall V5.C.Spectrum

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q K P B L R : Finset V} {x y z i k a b : V}

structure Start (G : SimpleGraph V) (Q P : Finset V) : Prop where
  two : ColOn G P 2
  small : P.card ≤ 5
  pins : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∈ P ∧ b ∈ P ∧
    ∃ i ∈ Q, ∃ k ∈ Q, i ≠ k ∧ i ≠ a ∧ i ≠ b ∧ k ≠ a ∧ k ≠ b ∧
      ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, x ∉ Q ∧ y ∉ Q ∧ z ∉ Q ∧ x ≠ y ∧
        G.Adj i x ∧ G.Adj i y ∧ G.Adj k z

omit [Fintype V] in
theorem start_of_tips (q : G.IsNClique 7 Q)
    (iq : i ∈ Q) (kq : k ∈ Q) (ik : i ≠ k)
    (xo : x ∉ Q) (yo : y ∉ Q) (zo : z ∉ Q)
    (xy : x ≠ y) (ix : G.Adj i x) (iy : G.Adj i y) (kz : G.Adj k z)
    (xz : ¬ G.Adj x z) (dx : degIn G Q x ≤ 3) (dy : degIn G Q y ≤ 3)
    (dz : degIn G Q z ≤ 3) : ∃ P, Start G Q P := by
  obtain ⟨p,pq,r⟩ := exists_mem_notMem_of_card_lt_card (show
      (anchors G Q x ∪ anchors G Q z).card < Q.card by
    rw [q.card_eq]
    exact (card_union_le ..).trans_lt (by change degIn G Q x + degIn G Q z < 7; omega))
  have px : ¬ G.Adj p x := fun e => r (mem_union_left _ (mem_anchors.mpr ⟨pq,e.symm⟩))
  have pz : ¬ G.Adj p z := fun e => r (mem_union_right _ (mem_anchors.mpr ⟨pq,e.symm⟩))
  obtain ⟨t,tq,s⟩ := exists_mem_notMem_of_card_lt_card (show
      (insert k (insert p (anchors G Q y))).card < Q.card by
    rw [q.card_eq]
    have := card_insert_le k (insert p (anchors G Q y))
    have := card_insert_le p (anchors G Q y)
    unfold degIn at dy
    omega)
  have ty : ¬ G.Adj t y := fun e => s
    (mem_insert_of_mem (mem_insert_of_mem (mem_anchors.mpr ⟨tq,e.symm⟩)))
  have kt : k ≠ t := fun e => s (e ▸ mem_insert_self ..)
  have pt : p ≠ t := fun e => s (e ▸ mem_insert_of_mem (mem_insert_self ..))
  have pair (u v : V) (n : ¬ G.Adj u v) : Indep G {u,v} := by
    intro w h l f e
    simp only [mem_insert,mem_singleton] at h f
    rcases h with rfl|rfl <;> rcases f with rfl|rfl
    · exact e.ne rfl
    · exact n e
    · exact n e.symm
    exact e.ne rfl
  have left : Indep G {p,x,z} := (pair x z xz).insert_of (by simp [px,pz])
  have one {D : Finset V} (h : Indep G D) : ColOn G D 1 :=
    ⟨fun _ => 0,by simp,fun _ v _ w e => (h _ v _ w e).elim⟩
  refine ⟨{p,x,z} ∪ {t,y},colOn_union_add (one left) (one (pair t y ty)),?_,p,pq,t,tq,pt,
    by simp,by simp,i,iq,k,kq,ik,fun e => px (e ▸ ix),fun e => ty (e ▸ iy),
    fun e => pz (e ▸ kz),kt,x,by simp,y,by simp,z,by simp,xo,yo,zo,xy,ix,iy,kz⟩
  have := card_insert_le p ({x,z} : Finset V)
  have := card_insert_le x ({z} : Finset V)
  have := card_insert_le t ({y} : Finset V)
  exact (card_union_le ..).trans (by simp only [card_singleton] at *; omega)

theorem Start.away (h : Start G Q P) (s : P ⊆ B) (m : Minimum G)
    (q : G.IsNClique 7 Q) (c : Crit G 6 L) (d : Disjoint B L) : Disjoint Q L := by
  obtain ⟨p,pq,t,tq,pt,pp,tp,i,iq,k,kq,ik,ip,it,kp,kt,
    x,xp,y,yp,z,zp,xo,yo,zo,xy,ix,iy,kz⟩ := h.pins
  have off (a) (ha : a ∈ P) : a ∉ L := disjoint_left.mp d (s ha)
  have count (A : Finset V) (a : A ⊆ Q) (r : ∀ v ∈ A, v ∉ L) :
      (L ∩ Q).card + A.card ≤ 7 := by
    have l := card_le_card (union_subset (inter_subset_right (s₁ := L)) a)
    rwa [card_union_of_disjoint (disjoint_right.mpr (fun _ e u =>
      r _ e (mem_inter.mp u).1)),q.card_eq] at l
  have need (v) (vq : v ∈ Q) (vl : v ∈ L) (W : Finset V)
      (w : W ⊆ anchors G (univ \ Q) v) (r : ∀ u ∈ W, u ∉ L) :
      4 + W.card ≤ (L ∩ Q).card := by
    have sub : anchors G L v ⊆ (L ∩ Q).erase v ∪ (anchors G (univ \ Q) v \ W) := by
      intro u hu
      obtain ⟨ul,e⟩ := mem_anchors.mp hu
      by_cases z : u ∈ Q
      · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,mem_inter.mpr ⟨ul,z⟩⟩)
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,z⟩,e⟩,fun b => r u b ul⟩)
    have b := (c.le_degIn vl).trans ((card_le_card sub).trans (card_union_le ..))
    rw [card_erase_of_mem (mem_inter.mpr ⟨vl,vq⟩),card_sdiff_of_subset w] at b
    have l := card_le_card w
    have u := outer q vq
    have := m.degree_le v
    unfold degIn at u
    omega
  have n := count {p,t} (by simp [insert_subset_iff,pq,tq]) (by simp [off _ pp,off _ tp])
  rw [card_pair pt] at n
  have il : i ∉ L := by
    intro iL
    have e := need i iq iL {x,y} (by simp [insert_subset_iff,mem_anchors,xo,yo,ix,iy])
      (by simp [off _ xp,off _ yp])
    rw [card_pair xy] at e
    omega
  have n := count {i,p,t} (by simp [insert_subset_iff,iq,pq,tq]) (by simp [il,off _ pp,off _ tp])
  rw [card_insert_of_notMem (by simp [ip,it]),card_pair pt] at n
  have kl : k ∉ L := by
    intro kL
    have e := need k kq kL {z} (by simp [mem_anchors,zo,kz]) (by simp [off _ zp])
    rw [card_singleton] at e
    omega
  have n := count {k,i,p,t} (by simp [insert_subset_iff,kq,iq,pq,tq]) (by simp [kl,il,off _ pp,off _ tp])
  rw [card_insert_of_notMem (by simp [ik.symm,kp,kt]),
    card_insert_of_notMem (by simp [ip,it]),card_pair pt] at n
  refine disjoint_left.mpr fun v hq hl => ?_
  have := need v hq hl ∅ (empty_subset _) (by simp)
  omega

theorem of_seen (q : G.IsNClique 7 Q) (sub : R ⊆ univ \ Q)
    {c : V → ℕ} (gc : Good G c R)
    (iq : i ∈ Q) (kq : k ∈ Q) (ik : i ≠ k)
    {r t : ℕ} (rt : r ≠ t)
    (ir : r ∈ seen G c R i) (it : t ∈ seen G c R i) (kr : r ∈ seen G c R k)
    (cap : ∀ v ∈ R, G.Adj i v ∨ G.Adj k v → degIn G Q v ≤ 3) :
    ∃ P, Start G Q P := by
  obtain ⟨x,xr,ix,hx⟩ := mem_seen.mp ir
  obtain ⟨y,yr,iy,hy⟩ := mem_seen.mp it
  obtain ⟨z,zr,kz,hz⟩ := mem_seen.mp kr
  exact start_of_tips q iq kq ik (mem_sdiff.mp (sub xr)).2 (mem_sdiff.mp (sub yr)).2
    (mem_sdiff.mp (sub zr)).2 (fun e => rt (hx.symm.trans ((congrArg c e).trans hy))) ix iy kz
    (fun e => gc.2 x xr z zr e (hx.trans hz.symm))
    (cap _ xr (.inl ix)) (cap _ yr (.inl iy)) (cap _ zr (.inr kz))

theorem start_pure (m : Minimum G) (q : G.IsNClique 7 Q) (p : BK9.F.Pure G Q) :
    ∃ P, Start G Q P := by
  obtain ⟨i,k,iq,kq,ik⟩ := one_lt_card_iff.mp (show 1 < Q.card by rw [q.card_eq]; decide)
  obtain ⟨c,gc⟩ := m.childMinimal.colOn (show univ \ Q ≠ univ from
    fun e => (mem_sdiff.mp (show i ∈ univ \ Q by rw [e]; simp)).2 iq)
  rcases A.Seven.trend m q (c := c) gc with ⟨r,t,rt,f,g⟩|⟨D,s,n,H,l,w⟩
  · exact of_seen q Subset.rfl (c := c) gc iq kq ik rt
      (mem_filter.mp (show i ∈ hits G Q c r by rwa [f])).2
      (mem_filter.mp (show i ∈ hits G Q c t by rwa [g])).2
      (mem_filter.mp (show k ∈ hits G Q c r by rwa [f])).2
      (fun _ h _ => p _ (mem_sdiff.mp h).2)
  obtain ⟨u,v,ud,vd,uv⟩ := one_lt_card_iff.mp (show 1 < D.card by omega)
  obtain ⟨a,b,ah,bh,ab⟩ := one_lt_card_iff.mp (show 1 < H.card by omega)
  exact of_seen q Subset.rfl (c := c) gc (s ud) (s vd) uv ab (by rwa [w _ ud])
    (by rwa [w _ ud]) (by rwa [w _ vd]) (fun _ h _ => p _ (mem_sdiff.mp h).2)

theorem start_near (m : Minimum G) (q : G.IsNClique 7 (insert a K)) (p : Near G K a b) :
    ∃ P, Start G (insert a K) P := by
  obtain ⟨i,k,iq,kq,ik⟩ := one_lt_card_iff.mp (show 1 < K.card by rw [p.core.card_eq]; decide)
  obtain ⟨c,gc⟩ := m.childMinimal.colOn (show F.rest K a b ≠ univ from fun e =>
    (mem_sdiff.mp (mem_sdiff.mp (show i ∈ F.rest K a b by rw [e]; simp)).1).2 iq)
  obtain ⟨H,n,u⟩ := p.rows m (c := c) gc
  obtain ⟨r,t,rh,th,rt⟩ := one_lt_card_iff.mp (show 1 < H.card by omega)
  refine of_seen q (R := F.rest K a b) ?_ (c := c) gc (mem_insert_of_mem iq) (mem_insert_of_mem kq)
    ik rt (by rwa [u _ iq]) (by rwa [u _ iq]) (by rwa [u _ kq]) ?_
  · intro v hv
    simp [F.rest] at hv
    simp [hv]
  intro v hv e
  have s : insert a K ⊆ insert a (insert b K) := insert_subset_insert _ (subset_insert ..)
  have y : 0 < degIn G K v := degIn_pos_iff.mpr
    (e.elim (fun z => ⟨i,iq,z.symm⟩) (fun z => ⟨k,kq,z.symm⟩))
  exact (degIn_mono s v).trans (((A.Fork.narrow m p hv).resolve_right y.ne').trans (by decide))

theorem start_eight (m : Minimum G) (q : G.IsNClique 7 Q) (q8 : G.IsNClique 8 (insert b Q)) :
    ∃ P, Start G Q P := by
  obtain ⟨D,sub,n,g,t⟩ := A.Fence.clean m q8
  obtain ⟨i,k,id,kd,ik⟩ := one_lt_card_iff.mp (show 1 < (D.erase b).card by
    by_cases h : b ∈ D
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega)
  obtain ⟨ne,im⟩ := mem_erase.mp id
  obtain ⟨nk,km⟩ := mem_erase.mp kd
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp
    (show 1 < (anchors G (univ \ insert b Q) i).card from lt_of_lt_of_eq (by decide : 1 < 2) (g i im).symm)
  obtain ⟨z,hz⟩ := card_pos.mp
    (show 0 < (anchors G (univ \ insert b Q) k).card from lt_of_lt_of_eq (by decide : 0 < 2) (g k km).symm)
  have lim (v) (h : v ∈ univ \ insert b Q) : v ∉ Q ∧ degIn G Q v ≤ 3 := by
    have l := (mem_sdiff.mp h).2
    exact ⟨fun e => l (mem_insert_of_mem e),(degIn_mono (subset_insert b Q) v).trans
      ((m.childMinimal.degIn_eight_le_one _ q8 v l).trans (by decide))⟩
  obtain ⟨xo,dx⟩ := lim x (mem_anchors.mp hx).1
  obtain ⟨yo,dy⟩ := lim y (mem_anchors.mp hy).1
  obtain ⟨zo,dz⟩ := lim z (mem_anchors.mp hz).1
  exact start_of_tips q ((mem_insert.mp (sub im)).resolve_left ne)
    ((mem_insert.mp (sub km)).resolve_left nk) ik xo yo zo xy
    (mem_anchors.mp hx).2 (mem_anchors.mp hy).2 (mem_anchors.mp hz).2
    (t _ im _ km ik x hx z hz) dx dy dz

theorem start (m : Minimum G) (q : G.IsNClique 7 Q) : ∃ P, Start G Q P := by
  by_cases p : BK9.F.Pure G Q
  · exact start_pure m q p
  unfold BK9.F.Pure at p
  push Not at p
  obtain ⟨y,yo,dy⟩ := p
  by_cases full : ∀ i ∈ Q, G.Adj y i
  · exact start_eight m q (q.insert full)
  push Not at full
  obtain ⟨x,xq,n⟩ := full
  have near : Near G (Q.erase x) x y := by
    refine ⟨⟨fun _ i _ j => q.isClique (mem_erase.mp i).2 (mem_erase.mp j).2,
      by rw [card_erase_of_mem xq,q.card_eq]⟩,fun e => n e.symm,fun e => yo (e ▸ xq),?_⟩
    intro i h
    obtain ⟨ne,iq⟩ := mem_erase.mp h
    exact ⟨q.isClique xq iq ne.symm,by_contra fun e => ne (two_misses m q yo dy iq xq e n)⟩
  have u := start_near m (by rwa [insert_erase xq]) near
  rwa [insert_erase xq] at u

theorem run (m : Minimum G) (q : G.IsNClique 7 Q) :
    ∃ P, Start G Q P ∧ ∀ D, P ⊆ D → ColOn G D 2 →
      ∃ B L, Closed G ∅ D B ∧ Tail G ∅ B L ∧ Disjoint Q L := by
  obtain ⟨P,p⟩ := start m q
  have g : Gate G ∅ P := ⟨by simp,by simp,p.two,by simp⟩
  refine ⟨P,p,fun D s c => ?_⟩
  obtain ⟨B,b,t⟩ := g.close s (by simp) c
  obtain ⟨L,r⟩ := t.tail m
  have d : Disjoint B L := disjoint_right.mpr (fun _ h u => (mem_sdiff.mp (r.sub h)).2
    (mem_union_right _ u))
  exact ⟨B,L,t,r,p.away (s.trans b) m q r.crit d⟩

theorem seven (m : Minimum G) (q : G.IsNClique 7 Q) :
    ∃ L, Disjoint Q L ∧ Crit G 6 L ∧ (∀ v ∈ L, degIn G L v ≤ 7) ∧
      ((∃ K ⊆ L, G.IsNClique 7 K) ∨
        (¬ CliqueOn G (V5.B.Layers.dense G L)) ∧
        ∃ C, V5.B.Rings.Cluster G (V5.B.Layers.dense G L) C 6) := by
  obtain ⟨P,p,h⟩ := run m q
  obtain ⟨B,L,_,r,d⟩ := h P Subset.rfl p.two
  exact ⟨L,d,r.crit,r.cap,r.choice⟩

theorem minimum (m : Minimum G) :
    ∃ Q L, G.IsNClique 7 Q ∧ Disjoint Q L ∧ Crit G 6 L ∧ (∀ v ∈ L, degIn G L v ≤ 7) := by
  obtain ⟨Q,q⟩ := minimum_seven m
  obtain ⟨L,d,c,h,_⟩ := seven m q
  exact ⟨Q,L,q,d,c,h⟩

end V5.C.Push

end

/-! ## Exchange.B.Barrier -/

section
namespace V5.B.Barrier

open Finset BK9 BK9.K6Free BK9.Reverse V5.B.Three V5.B.Layers V5.C.Push V5.C.Wall

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q R T A B P D : Finset V} {x y z w i : V}

omit [Fintype V] in
theorem extend (q : G.IsNClique 7 Q) (p : F.Pure G Q)
    (c : ColOn G P 2) (n : P.card ≤ 5) (d : Disjoint P Q) :
    ∃ D, P ⊆ D ∧ ColOn G D 2 ∧ ¬ Disjoint D Q := by
  obtain ⟨S,U,e,a,b,h⟩ := colOn_split (a := 1) (r := 1) c
  have get (S U : Finset V) (eq : S ∪ U = P) (g : ColOn G S 1) (f : ColOn G U 1)
      (size : S.card ≤ 2) : ∃ D, P ⊆ D ∧ ColOn G D 2 ∧ ¬ Disjoint D Q := by
    have sub : S ⊆ P := eq ▸ subset_union_left
    have l : (S.biUnion (anchors G Q)).card < Q.card := by
      have t := sum_le_sum (s := S) (f := fun v => (anchors G Q v).card)
        (g := fun _ => 3) (fun v i => p v (disjoint_left.mp d (sub i)))
      rw [sum_const,smul_eq_mul] at t
      rw [q.card_eq]
      exact card_biUnion_le.trans_lt (by omega)
    obtain ⟨v,hv,a⟩ := exists_mem_notMem_of_card_lt_card l
    have z : anchors G S v = ∅ := eq_empty_iff_forall_notMem.mpr fun u i => a
      (mem_biUnion.mpr ⟨u,(mem_anchors.mp i).1,mem_anchors.mpr ⟨hv,(mem_anchors.mp i).2.symm⟩⟩)
    have k : v ∉ S := fun m => disjoint_left.mp d (sub m) hv
    have col : ColOn G (insert v S) 1 := colOn_of_degIn_lt (by rwa [erase_insert k])
      (by rw [degIn_insert_self,degIn,z]; simp)
    exact ⟨insert v S ∪ U,eq ▸ union_subset_union (subset_insert ..) Subset.rfl,
      colOn_union_add col f,not_disjoint_iff.mpr ⟨v,mem_union_left _ (mem_insert_self ..),hv⟩⟩
  rw [← e,card_union_of_disjoint a] at n
  rcases le_total S.card U.card with l|l
  · exact get S U e b h (by omega)
  exact get U S ((union_comm ..).trans e) h b (by omega)

theorem other (m : Mule G) (z : Bare G) (q : G.IsNClique 7 Q)
    (i : x ∈ Q) (dx : G.degree x = 8) (r : G.IsNClique 7 R) (n : Q ≠ R) :
    ∃ v ∈ R, v ∈ anchors G (univ \ Q) x ∧ G.degree v = 8 := by
  have g := minimum_of_mule m
  have e := F.pure_disjoint g q (Three.pure m z q) r n
  obtain ⟨v,h,d⟩ := low g z r
  have u := disjoint_right.mp e h
  exact ⟨v,h,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,u⟩,m.low_adj dx d
    (fun l => u (l ▸ i))⟩,d⟩

theorem ends (q : G.IsNClique 7 Q) (i : x ∈ Q)
    (dx : G.degree x = 8) (yq : y ∉ Q) (zq : z ∉ Q)
    (xy : G.Adj x y) (xz : G.Adj x z) (n : y ≠ z) :
    anchors G (univ \ Q) x = {y,z} := by
  have h := F.outer q i
  have l : (anchors G (univ \ Q) x).card ≤ 2 := by
    change degIn G (univ \ Q) x ≤ 2
    omega
  exact (eq_of_subset_of_card_le (insert_subset
    (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,yq⟩,xy⟩)
    (singleton_subset_iff.mpr (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,zq⟩,xz⟩)))
    (by rw [card_pair n]; exact l)).symm

omit [Fintype V] in
theorem pins (p : F.Pure G Q) (q : G.IsNClique 7 Q)
    (jx : x ∈ Q) (h : i ∈ Q) (n : x ≠ i)
    (o : y ∉ Q) (l : z ∉ Q) (u : w ∉ Q) (d : y ≠ z)
    (a : G.Adj x y) (b : G.Adj x z) (e : G.Adj i w)
    (no : ¬ G.Adj y w)
    (thin : ∀ v ∈ Q, v ≠ x → ¬ G.Adj y v ∧ ¬ G.Adj z v) :
    ∃ P, Start G Q P ∧ y ∈ P ∧ z ∈ P := by
  obtain ⟨j,jq,r⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x (insert i (anchors G Q w))).card < Q.card by
      have := card_insert_le x (insert i (anchors G Q w))
      have := card_insert_le i (anchors G Q w)
      have v : (anchors G Q w).card ≤ 3 := p w u
      rw [q.card_eq]; omega)
  obtain ⟨k,kq,t⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,i,j} : Finset V).card < Q.card by
      have := card_insert_le x ({i,j} : Finset V)
      have := card_insert_le i ({j} : Finset V)
      rw [card_singleton] at this
      rw [q.card_eq]; omega)
  simp only [mem_insert,mem_singleton,mem_anchors,not_or] at r t
  have yj := (thin j jq r.1).1
  have zk := (thin k kq t.1).2
  have jw : ¬ G.Adj j w := fun g => r.2.2 ⟨jq,g.symm⟩
  have one (S : Finset V) (h : Indep G S) : ColOn G S 1 :=
    ⟨fun _ => 0,by simp,fun _ i _ j l => (h _ i _ j l).elim⟩
  have f : ColOn G {j,y,w} 1 := by
    apply one
    intro s hs v hv g
    simp only [mem_insert,mem_singleton] at hs hv
    grind [SimpleGraph.Adj.symm]
  have g : ColOn G {k,z} 1 := by
    apply one
    intro s hs v hv edge
    simp only [mem_insert,mem_singleton] at hs hv
    grind [SimpleGraph.Adj.symm]
  refine ⟨{j,y,w} ∪ {k,z},⟨colOn_union_add f g,?_,j,jq,k,kq,(Ne.symm t.2.2),by simp,by simp,
    x,jx,i,h,n,(Ne.symm r.1),(Ne.symm t.1),(Ne.symm r.2.1),(Ne.symm t.2.1),y,by simp,z,by simp,w,by simp,
    o,l,u,d,a,b,e⟩,by simp,by simp⟩
  have := card_insert_le j ({y,w} : Finset V)
  have := card_insert_le y ({w} : Finset V)
  have := card_insert_le k ({z} : Finset V)
  exact (card_union_le ..).trans (by simp only [card_singleton] at *; omega)

theorem separate (m : Mule G) (bare : Bare G) (q : G.IsNClique 7 Q)
    (r : G.IsNClique 7 R) (t : G.IsNClique 7 T)
    (qr : Q ≠ R) (qt : Q ≠ T) (rt : R ≠ T) :
    ∃ P, Start G Q P ∧ ∀ K, G.IsNClique 7 K → K ≠ Q → ¬ Disjoint P K := by
  have g := minimum_of_mule m
  have a := F.pure_disjoint g q (Three.pure m bare q) r qr
  have b := F.pure_disjoint g q (Three.pure m bare q) t qt
  have c := F.pure_disjoint g r (Three.pure m bare r) t rt
  obtain ⟨x,j,dx⟩ := low g bare q
  obtain ⟨y,k,hy,dy⟩ := other m bare q j dx r qr
  obtain ⟨z,h,hz,dz⟩ := other m bare q j dx t qt
  have xy := (mem_anchors.mp hy).2
  have xz := (mem_anchors.mp hz).2
  have yz : y ≠ z := fun e => disjoint_left.mp c k (e.symm ▸ h)
  have yt := disjoint_left.mp c k
  have zr := disjoint_right.mp c h
  have yq := disjoint_right.mp a k
  have zq := disjoint_right.mp b h
  have xr := disjoint_left.mp a j
  have xt := disjoint_left.mp b j
  have l := m.low_adj dy dz yz
  have xe := ends q j dx yq zq xy xz yz
  have ye := ends r k dy xr zr xy.symm l xz.ne
  have ze := ends t h dz xt yt xz.symm l.symm xy.ne
  have out {H : Finset V} {p u v : V} (f : anchors G (univ \ H) p = {x,u})
      (e : G.Adj p v) (vx : v ≠ x) (vu : v ≠ u) : v ∈ H := by
    by_contra vo
    have h : v ∈ anchors G (univ \ H) p := mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,vo⟩,e⟩
    simp [f,vx,vu] at h
  have thin (v) (vq : v ∈ Q) (vx : v ≠ x) : ¬ G.Adj y v ∧ ¬ G.Adj z v :=
    ⟨fun e => disjoint_left.mp a vq (out ye e vx (fun l => zq (l ▸ vq))),
      fun e => disjoint_left.mp b vq (out ze e vx (fun l => yq (l ▸ vq)))⟩
  obtain ⟨i,f⟩ := card_pos.mp (show 0 < (Q.erase x).card by
    rw [card_erase_of_mem j,q.card_eq]; decide)
  obtain ⟨ix,iq⟩ := mem_erase.mp f
  obtain ⟨w,o,iw⟩ := (degIn_pos_iff (G := G) (v := i) (J := univ \ Q)).mp (by
    have v := g.crit.le_degIn (mem_univ i)
    rw [degIn_univ] at v
    have := F.outer q iq
    omega)
  have wo := (mem_sdiff.mp o).2
  have wy : w ≠ y := fun e => (thin i iq ix).1 (e ▸ iw.symm)
  have wz : w ≠ z := fun e => (thin i iq ix).2 (e ▸ iw.symm)
  have wx : w ≠ x := fun e => wo (e.symm ▸ j)
  have get : ∃ P, Start G Q P ∧ y ∈ P ∧ z ∈ P := by
    by_cases u : G.Adj y w
    · have no : ¬ G.Adj z w := fun e =>
        disjoint_left.mp c (out ye u wx wz) (out ze e wx wy)
      obtain ⟨P,p,v,s⟩ := pins (Three.pure m bare q) q j iq ix.symm zq yq wo yz.symm
        xz xy iw no (fun _ d n => (thin _ d n).symm)
      exact ⟨P,p,s,v⟩
    exact pins (Three.pure m bare q) q j iq ix.symm yq zq wo yz xy xz iw u thin
  obtain ⟨P,p,yp,zp⟩ := get
  refine ⟨P,p,?_⟩
  intro K u n
  obtain ⟨v,i,h,_⟩ := other m bare q j dx u n.symm
  rw [xe,mem_insert,mem_singleton] at h
  exact not_disjoint_iff.mpr ⟨v,h.elim (fun l => l.symm ▸ yp) (fun l => l.symm ▸ zp),i⟩

theorem wall (m : Mule G) (bare : Bare G) (q : G.IsNClique 7 Q) :
    ∃ P D, Start G Q P ∧ P ⊆ D ∧ D.card ≤ 6 ∧ ColOn G D 2 ∧
      ∀ K, G.IsNClique 7 K → ¬ Disjoint D K := by
  have self (P) (p : Start G Q P) : ¬ Disjoint P Q := by
    obtain ⟨a,h,_,_,_,l,_⟩ := p.pins
    exact not_disjoint_iff.mpr ⟨_,l,h⟩
  by_cases u : ∃ R, G.IsNClique 7 R ∧ Q ≠ R
  case neg =>
    obtain ⟨P,p⟩ := start (minimum_of_mule m) q
    exact ⟨P,P,p,Subset.rfl,le_trans p.small (by decide),p.two,fun K k =>
      (show Q = K from by_contra fun n => u ⟨K,k,n⟩) ▸ self P p⟩
  obtain ⟨R,r,n⟩ := u
  by_cases v : ∃ T, G.IsNClique 7 T ∧ Q ≠ T ∧ R ≠ T
  · obtain ⟨T,t,h,k⟩ := v
    obtain ⟨P,p,a⟩ := separate m bare q r t n h k
    exact ⟨P,P,p,Subset.rfl,le_trans p.small (by decide),p.two,fun K u =>
      Classical.byCases (fun e : K = Q => e.symm ▸ self P p) (a K u)⟩
  obtain ⟨P,p⟩ := start (minimum_of_mule m) q
  have get : ∃ D, P ⊆ D ∧ D.card ≤ 6 ∧ ColOn G D 2 ∧ ¬ Disjoint D R := by
    by_cases d : Disjoint P R
    · obtain ⟨D,s,c,a⟩ := extend r (Three.pure m bare r) p.two p.small d
      obtain ⟨x,l,j⟩ := not_disjoint_iff.mp a
      exact ⟨insert x P,subset_insert ..,(card_insert_le ..).trans (Nat.succ_le_succ p.small),
        c.mono (insert_subset l s),not_disjoint_iff.mpr ⟨x,mem_insert_self ..,j⟩⟩
    exact ⟨P,Subset.rfl,le_trans p.small (by decide),p.two,d⟩
  obtain ⟨D,s,d,c,h⟩ := get
  refine ⟨P,D,p,s,d,c,?_⟩
  intro K k
  by_cases e : Q = K
  · subst K
    exact fun g => self P p (g.mono_left s)
  exact (show R = K from by_contra fun l => v ⟨K,k,e,l⟩) ▸ h

theorem run (m : Mule G) (bare : Bare G) (q : G.IsNClique 7 Q) :
    ∃ D, D.card ≤ 6 ∧ ColOn G D 2 ∧ ∀ P, D ⊆ P → ColOn G P 2 →
      ∃ B L, Closed G ∅ P B ∧ Tail G ∅ B L ∧ Disjoint Q L ∧ Project G L 6 ∧
        ¬ CliqueOn G (dense G L) ∧ ∃ C, Rings.Cluster G (dense G L) C 6 := by
  have g := minimum_of_mule m
  obtain ⟨U,D,u,i,l,c,h⟩ := wall m bare q
  refine ⟨D,l,c,?_⟩
  intro P s k
  have a : Gate G ∅ P := ⟨by simp,by simp,k,by simp⟩
  obtain ⟨B,j,b⟩ := a.close Subset.rfl (by simp) k
  obtain ⟨L,t⟩ := b.tail g
  have d : Disjoint B L := disjoint_right.mpr (fun _ m n =>
    (mem_sdiff.mp (t.sub m)).2 (mem_union_right _ n))
  have no (K) (p : K ⊆ L) (r : G.IsNClique 7 K) : False :=
    h K r ((d.mono_left (s.trans j)).mono_right p)
  obtain ⟨v,w⟩ := t.crit.nonempty
  exact ⟨B,L,b,t,u.away (i.trans (s.trans j)) g q t.crit d,
    ⟨t.crit.1,⟨v,mem_removable.mpr ⟨w,t.crit.2 _ w⟩⟩,
      fun _ e => t.cap _ (mem_removable.mp e).1,no⟩,
    t.choice.resolve_left (fun ⟨_,s,r⟩ => no _ s r)⟩

end V5.B.Barrier

end

/-! ## Exchange.B.Triple -/

section
namespace V5.B.Triple

open Finset BK9 BK9.K6Free BK9.Reverse BK9.F BK9.F.Credit V5.B.Thicket

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a b c : Board V} {P Q R S T E L : Finset V} {p q x y z v w : V}

theorem next (m : Mule G) (u : Three.Bare G) (r : Credit.Ready G a) :
    ∃ b P p, Credit.Top G a b ∧ Snag G a b P p := by
  have n := Orchard.impossible m u (a := a)
  obtain ⟨b,t,no⟩ := not_forall.mp (show ¬ ∀ b, Credit.Top G a b →
    ∃ Q, Credit.Clean G b.X b.H Q from fun h => n ⟨r,h⟩) |>.imp fun _ h => not_imp.mp h
  obtain ⟨P,p,s⟩ := (clean m u t).resolve_right no
  exact ⟨b,P,p,t,s⟩

theorem reach (g : Minimum G) (r : Credit.Ready G b) (s : Snag G a b P p)
    (i : x ∈ P) (d : G.degree x = 8) :
    ∃ c, Credit.Step G b c p x := by
  obtain ⟨Q,E,Z,f,eq,tr,mv⟩ := r.marked g s.rem s.group s.here
  have full := (f.full (by rw [Board.outside (b := b) s.rem]; exact r.focus.stable)
    g (by rw [Board.outside (b := b) s.rem];exact s.rem)
    (by rw [Board.outside (b := b) s.rem];exact ne_of_eq_of_ne s.four (by decide))).1
  have key := Parts.mem_keys.mpr (show x ∈ P ∧ ∀ w ∈ P, w ≠ x → G.Adj w x from
    ⟨i,fun _ j => s.seven.isClique j i⟩)
  refine ⟨_,mv x ?_⟩
  rw [full,← eq]
  exact mem_inter.mpr ⟨(mem_erase.mp (show x ∈ Q.erase p by
    rw [← tr]; exact mem_inter.mpr ⟨i,(s.old _ i d).2⟩)).2,key⟩

theorem force (m : Minimum G) (a₀ : Credit.Ready G a)
    (k : Credit.Group G a.X P) (i : x ∈ P) (d : G.degree x = 8)
    (r : x ∈ removable G a.H 3) (e : G.Adj x y) (n : y ∉ P) :
    y ∈ removable G a.H 3 := by
  have f := k.five m a₀.focus.stable r i
  have h := a₀.focus.stable.split.1.degree m r
  change 3 ≤ degIn G a.H x ∧ degIn G a.H x ≤ 4 at h
  have b := Orbit.degree G a.D x
  change degIn G a.D x + degIn G a.H x = _ at b
  have l := degIn_mono (G := G) (inter_subset_right (s₁ := P) (s₂ := a.D)) x
  have j : y ∈ a.H := by
    apply mem_compl.mpr
    intro u
    have t := degIn_mono (G := G) (insert_subset u (inter_subset_right (s₁ := P))) x
    rw [degIn_insert_of_notMem (by simp [n]),ite_eq_left e] at t
    omega
  exact low_propagates (a₀.focus.stable.split.1.not_three m) r (by omega) j e

structure Pair (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (P Q : Finset V) (x y : V) : Prop where
  ready : Credit.Ready G a
  left : Credit.Group G a.X P
  right : Credit.Group G a.X Q
  lp : G.IsNClique 7 P
  rq : G.IsNClique 7 Q
  dis : Disjoint P Q
  xp : x ∈ P
  yq : y ∈ Q
  dx : G.degree x = 8
  dy : G.degree y = 8
  rx : x ∈ removable G a.H 3
  ry : y ∈ removable G a.H 3

theorem pair (m : Mule G) (u : Three.Bare G) : ∃ a P Q x y, Pair G a P Q x y := by
  have g := minimum_of_mule m
  obtain ⟨a,r⟩ := Credit.ready_exists g
  obtain ⟨b,P,p,t,s⟩ := next m u r
  obtain ⟨c,Q,q,l,h⟩ := next m u t.reach.ready
  obtain ⟨x,i,d⟩ := Three.low g u s.seven
  obtain ⟨y,j,f⟩ := Three.low g u h.seven
  have ne : P ≠ Q := fun e => mem_compl.mp (h.old x (e ▸ i) d).1 (s.old x i d).2
  have z := F.pure_disjoint g s.seven (Three.pure m u s.seven) h.seven ne
  obtain ⟨w,o⟩ := reach g t.reach.ready s i d
  have k := (o.agree.groups P).mp s.group
  have e := m.low_adj d f (fun h => disjoint_left.mp z (h ▸ i) j)
  exact ⟨w,P,Q,x,y,o.target,k,(o.agree.groups Q).mp ((l.reach.agree.groups Q).mpr h.group),
    s.seven,h.seven,z,i,j,d,f,o.toH,force g o.target k i d o.toH e (disjoint_right.mp z j)⟩

theorem Pair.safe (h : Pair G a P Q x y) (m : Mule G) (u : Three.Bare G) :
    ∃ z, Glade.Safe G a {x,y} z := by
  have g := minimum_of_mule m
  have sz := F.outer h.lp h.xp
  obtain ⟨z,i,n⟩ := exists_mem_ne (show 1 < (anchors G (univ \ P) x).card by
    unfold degIn at sz;have := h.dx;omega) y
  obtain ⟨o,e⟩ := mem_anchors.mp i
  have zp := (mem_sdiff.mp o).2
  have f := m.low_adj h.dx h.dy (fun n => disjoint_left.mp h.dis (n ▸ h.xp) h.yq)
  have bx : Belongs G a.X x := ⟨_,h.left,h.xp⟩
  have by' : Belongs G a.X y := ⟨_,h.right,h.yq⟩
  have rz := force g h.ready h.left h.xp h.dx h.rx e zp
  refine ⟨z,⟨h.ready,insert_subset (mem_removable.mp h.rx).1
    (singleton_subset_iff.mpr (mem_removable.mp h.ry).1),?_,rz,⟨_,bx,e.symm⟩⟩,?_⟩
  · intro w j
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl <;> assumption
  intro b t w r k
  have rb : x ∈ removable G b.H 3 := by
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl
    · exact r
    exact force g t.reach.ready ((t.reach.agree.groups Q).mp h.right)
      h.yq h.dy r f.symm (disjoint_left.mp h.dis h.xp)
  have r' := force g t.reach.ready ((t.reach.agree.groups P).mp h.left) h.xp h.dx rb e zp
  by_cases a' : Belongs G a.X z
  · have z' : z ∉ ({x,y} : Finset V) := by simp [e.ne.symm,n]
    exact mem_compl.mp (mem_removable.mp rz).1
      (t.new g (noalt g u) z' r' ((t.reach.agree.groups.member _).mp a')).1.1
  exact t.no g r' (.inr ⟨rfl,a'⟩)

theorem Pair.third (h : Pair G a P Q x y) (m : Mule G) (u : Three.Bare G) :
    ∃ R z, Credit.Group G a.X R ∧ G.IsNClique 7 R ∧ Disjoint P R ∧ Disjoint Q R ∧
      z ∈ R ∧ G.degree z = 8 ∧ z ∈ removable G a.H 3 := by
  obtain ⟨v,d⟩ := h.safe m u
  obtain ⟨R,k,r,i⟩ := Glade.third m u d
  have g := minimum_of_mule m
  have xr := disjoint_left.mp i (mem_insert_self ..)
  have yr := disjoint_left.mp i (mem_insert_of_mem (mem_singleton_self _))
  have pr := F.pure_disjoint g h.lp (Three.pure m u h.lp) r (fun e => xr (e ▸ h.xp))
  have qr := F.pure_disjoint g h.rq (Three.pure m u h.rq) r (fun e => yr (e ▸ h.yq))
  obtain ⟨z,j,dz⟩ := Three.low g u r
  exact ⟨R,z,k,r,pr,qr,j,dz,force g h.ready h.left h.xp h.dx h.rx
    (m.low_adj h.dx dz (fun e => xr (e.symm ▸ j))) (disjoint_right.mp pr j)⟩

structure Triangle (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (P Q R : Finset V) (x y z : V) : Prop extends Pair G a P Q x y where
  last : Credit.Group G a.X R
  seven : G.IsNClique 7 R
  pr : Disjoint P R
  qr : Disjoint Q R
  zr : z ∈ R
  dz : G.degree z = 8
  rz : z ∈ removable G a.H 3

theorem triangle (m : Mule G) (u : Three.Bare G) :
    ∃ a P Q R x y z, Triangle G a P Q R x y z := by
  obtain ⟨a,P,Q,x,y,h⟩ := pair m u
  obtain ⟨R,z,k,r,p,q,i,d,v⟩ := h.third m u
  exact ⟨a,P,Q,R,x,y,z,h,k,r,p,q,i,d,v⟩

theorem Triangle.only (t : Triangle G a P Q R x y z) (m : Mule G) (u : Three.Bare G)
    (k : G.IsNClique 7 S) : S = P ∨ S = Q ∨ S = R := by
  obtain ⟨v,i,f⟩ := Three.low (minimum_of_mule m) u k
  have yx := disjoint_right.mp t.dis t.yq
  have zx := disjoint_right.mp t.pr t.zr
  have n : y ≠ z := fun e => disjoint_left.mp t.qr (e ▸ t.yq) t.zr
  have e := Barrier.ends t.lp t.xp t.dx yx zx
    (m.low_adj t.dx t.dy (fun e => yx (e ▸ t.xp)))
    (m.low_adj t.dx t.dz (fun e => zx (e ▸ t.xp))) n
  have p : v ∈ P ∨ v = y ∨ v = z := by
    by_cases l : v ∈ P
    · exact .inl l
    have o : v ∈ anchors G (univ \ P) x := mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,l⟩,m.low_adj t.dx f (fun d => l (d ▸ t.xp))⟩
    rw [e,mem_insert,mem_singleton] at o
    exact .inr o
  have eq (W) (j : v ∈ W) (q : G.IsNClique 7 W) : S = W :=
    by_contra fun ne => disjoint_left.mp (F.pure_disjoint (minimum_of_mule m) k
      (Three.pure m u k) q ne) i j
  exact p.imp (fun h => eq _ h t.lp)
    (fun h => h.imp (fun (r : v = y) => eq _ (r.symm ▸ t.yq) t.rq) (fun (r : v = z) => eq _ (r.symm ▸ t.zr) t.seven))

theorem Triangle.lows (t : Triangle G a P Q R x y z) (m : Mule G) (v : V) :
    G.degree v = 8 ↔ v ∈ ({x,y,z} : Finset V) := by
  have xy : x ≠ y := fun e => disjoint_left.mp t.dis (e ▸ t.xp) t.yq
  have xz : x ≠ z := fun e => disjoint_left.mp t.pr (e ▸ t.xp) t.zr
  have yz : y ≠ z := fun e => disjoint_left.mp t.qr (e ▸ t.yq) t.zr
  have e := Barrier.ends t.lp t.xp t.dx (disjoint_right.mp t.dis t.yq)
    (disjoint_right.mp t.pr t.zr) (m.low_adj t.dx t.dy xy) (m.low_adj t.dx t.dz xz) yz
  have f := Barrier.ends t.rq t.yq t.dy (disjoint_left.mp t.dis t.xp)
    (disjoint_right.mp t.qr t.zr) (m.low_adj t.dy t.dx xy.symm) (m.low_adj t.dy t.dz yz) xz
  simp only [mem_insert,mem_singleton]
  constructor
  · intro d
    by_cases i : v ∈ P
    · have h : v ∈ anchors G (univ \ Q) y := mem_anchors.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp t.dis i⟩,
          m.low_adj t.dy d (fun a => disjoint_left.mp t.dis (a.symm ▸ i) t.yq)⟩
      rw [f,mem_insert,mem_singleton] at h
      tauto
    have h : v ∈ anchors G (univ \ P) x := mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,i⟩,m.low_adj t.dx d (fun a => i (a ▸ t.xp))⟩
    rw [e,mem_insert,mem_singleton] at h
    exact .inr h
  rintro (rfl|rfl|rfl)
  · exact t.dx
  · exact t.dy
  exact t.dz

theorem triple (m : Mule G) (u : Three.Bare G) : Three.Triple G := by
  obtain ⟨a,P,Q,R,x,y,z,t⟩ := triangle m u
  have ne {X Y : Finset V} {w : V} (i : w ∈ X) (d : Disjoint X Y) : X ≠ Y :=
    fun e => disjoint_left.mp d i (e ▸ i)
  refine ⟨{P,Q,R},card_eq_three.mpr ⟨_,_,_,ne t.xp t.dis,ne t.xp t.pr,ne t.yq t.qr,rfl⟩,?_,?_⟩
  · intro A ha D hd n
    simp only [SetLike.mem_coe,mem_insert,mem_singleton] at ha hd
    rcases ha with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
      first | exact (n rfl).elim | exact t.dis | exact t.pr | exact t.qr | exact t.dis.symm |
        exact t.pr.symm | exact t.qr.symm
  have g := minimum_of_mule m
  have get (S : Finset V) (w : V) (i : w ∈ S) (q : G.IsNClique 7 S)
      (h : ∀ v ∈ S, G.degree v = 8 → v = w) : G.IsNClique 7 S ∧ Pure G S ∧
      (S.filter fun v => G.degree v = 9).card ≥ 6 := by
    have sub : S.erase w ⊆ S.filter fun v => G.degree v = 9 := by
      intro v hv
      obtain ⟨n,j⟩ := mem_erase.mp hv
      have l := g.crit.le_degIn (mem_univ v)
      rw [degIn_univ] at l
      have := m.degree_le v
      have r : G.degree v ≠ 8 := fun d => n (h v j d)
      exact mem_filter.mpr ⟨j,by omega⟩
    have le := card_le_card sub
    rw [card_erase_of_mem i,q.card_eq] at le
    exact ⟨q,Three.pure m u q,le⟩
  intro K i
  simp only [mem_insert,mem_singleton] at i
  rcases i with rfl|rfl|rfl
  · apply get _ _ t.xp t.lp
    intro v j d
    have h := (t.lows m v).mp d
    simp only [mem_insert,mem_singleton] at h
    exact h.resolve_right (fun o => o.elim
      (fun e => disjoint_left.mp t.dis (e ▸ j) t.yq) (fun e => disjoint_left.mp t.pr (e ▸ j) t.zr))
  · apply get _ _ t.yq t.rq
    intro v j d
    have h := (t.lows m v).mp d
    simp only [mem_insert,mem_singleton] at h
    exact (h.resolve_left (fun e => disjoint_left.mp t.dis t.xp (e ▸ j))).resolve_right
      (fun e => disjoint_left.mp t.qr (e ▸ j) t.zr)
  apply get _ _ t.zr t.seven
  intro v j d
  have h := (t.lows m v).mp d
  simp only [mem_insert,mem_singleton] at h
  exact (h.resolve_left (fun e => disjoint_left.mp t.pr t.xp (e ▸ j))).resolve_left
    (fun e => disjoint_left.mp t.qr t.yq (e ▸ j))

theorem split (m : Mule G) : (∃ Q, G.IsNClique 7 Q ∧ Full G Q) ∨ Three.Triple G := by
  by_cases h : Three.Bare G
  · exact .inr (triple m h)
  unfold Three.Bare at h
  push Not at h
  exact .inl h

end V5.B.Triple

end
