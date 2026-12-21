import HighSeven.Binding
import HighSeven.Six
import HighSeven.Ladder

/-! ## Exchange.A.Triad -/

section
namespace V5.A.Triad
open Finset BK9 BK9.F BK9.Reverse BK9.K6Free BK9.MuleLists
open V5.B.Pins V5.B.Palette V5.Questions

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q F L K : Finset V} {x y z w : V} {c : V → ℕ} {P R S : Finset ℕ}

theorem off_color (t : Tie G Q F L x y) {v : V}
    (vl : v ∈ L) (vx : v ≠ x) (vy : v ≠ y) (high : 7 ≤ degIn G L v)
    {A : Finset ℕ} (n : A.card = 5) (h : ∀ i ∈ L.erase v, c i ∈ A)
    (g : ∀ i ∈ L.erase v, ∀ j ∈ L.erase v, G.Adj i j → c i ≠ c j) :
    c x = c y := by
  let e := A.equivFin
  let f := fun i => if p : i ∈ L.erase v then (e ⟨c i,h _ p⟩).val else 0
  have inj (i) (hi : i ∈ L.erase v) (j) (hj : j ∈ L.erase v) (eq : f i = f j) : c i = c j := by
    simp only [f,dite_eq_left hi,dite_eq_left hj] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  apply inj _ (mem_erase.mpr ⟨vx.symm,t.xl⟩) _ (mem_erase.mpr ⟨vy.symm,t.yl⟩)
  apply t.off v vl vx vy high f _ (fun i hi j hj ad r => g _ hi _ hj ad (inj i hi j hj r))
  intro i hi
  rw [← n]
  simp only [f,dite_eq_left hi]
  exact Fin.isLt _

abbrev Bond (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (P : Finset ℕ) (x y : V) := Tie G Q (front Q c P) (back Q c P) x y

theorem colors (k : Cut G Q c P) (b : Blocked G (back Q c P) x y K)
    (xl : x ∈ back Q c P) :
    K.image c = (range 8 \ P).erase (c x) := by
  have inj : Set.InjOn c (K : Set V) := by
    intro i hi j hj eq
    exact by_contra fun ne => k.good.2 i (mem_filter.mp (b.sub hi)).1
      j (mem_filter.mp (b.sub hj)).1 (b.four.isClique hi hj ne) eq
  apply eq_of_subset_of_card_le
  · intro d h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨vr,vp⟩ := mem_filter.mp (b.sub hv)
    exact mem_erase.mpr ⟨(k.good.2 x (mem_filter.mp xl).1 v vr (b.left v hv)).symm,
      mem_sdiff.mpr ⟨mem_range.mpr (k.good.1 v vr),vp⟩⟩
  have h : c x ∈ range 8 \ P := mem_sdiff.mpr
    ⟨mem_range.mpr (k.good.1 _ (mem_filter.mp xl).1),(mem_filter.mp xl).2⟩
  rw [card_image_of_injOn inj,b.four.card_eq,card_erase_of_mem h,card_sdiff_of_subset k.sub,
    k.size,card_range]

theorem triad (k : Cut G Q c P) (r : Cut G Q c R) (s : Cut G Q c S)
    (a : Bond G Q c P x y) (b : Bond G Q c R x z) (e : Bond G Q c S x w)
    (small : (P ∪ R ∪ S).card ≤ 5)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (eqy : c y = c x) (eqz : c z = c x) (eqw : c w = c x) :
    ForcedPair G Q := by
  by_contra no
  obtain ⟨A,ha⟩ := a.block no
  obtain ⟨B,hb⟩ := b.block no
  obtain ⟨C,hc⟩ := e.block no
  let L := back Q c P
  let N := anchors G L x \ A
  have ns : N.card ≤ 1 := by
    unfold N
    rw [card_sdiff_of_subset ha.subx,ha.four.card_eq]
    have m : (anchors G (back Q c P) x).card ≤ 5 := a.dx
    omega
  obtain ⟨d,dr,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (c x) (P ∪ R ∪ S ∪ N.image c)).card < (range 8).card by
      have := card_union_le (P ∪ R ∪ S) (N.image c)
      have := card_insert_le (c x) (P ∪ R ∪ S ∪ N.image c)
      have := card_image_le (s := N) (f := c)
      rw [card_range]
      omega)
  simp only [mem_insert,mem_union,not_or] at miss
  obtain ⟨dx,⟨⟨dp,dq⟩,ds⟩,dn⟩ := miss
  obtain ⟨v,hv,cv⟩ := mem_image.mp (show d ∈ A.image c by
    rw [colors k ha a.xl]; exact mem_erase.mpr ⟨dx,mem_sdiff.mpr ⟨dr,dp⟩⟩)
  have unique (u) (ul : u ∈ L) (ad : G.Adj x u) (cu : c u = d) : u = v := by
    have m : u ∈ A := by_contra fun n => dn (mem_image.mpr
      ⟨u,mem_sdiff.mpr ⟨mem_anchors.mpr ⟨ul,ad⟩,n⟩,cu⟩)
    exact by_contra fun ne => k.good.2 u (mem_filter.mp ul).1 v (mem_filter.mp (ha.sub hv)).1
      (ha.four.isClique m hv ne) (cu.trans cv.symm)
  have vb : v ∈ B := by
    obtain ⟨u,h,ud⟩ := mem_image.mp (show d ∈ B.image c by
      rw [colors r hb b.xl]; exact mem_erase.mpr ⟨dx,mem_sdiff.mpr ⟨dr,dq⟩⟩)
    exact unique u (mem_filter.mpr ⟨(mem_filter.mp (hb.sub h)).1,ud.symm ▸ dp⟩)
      (hb.left u h) ud ▸ h
  have vc : v ∈ C := by
    obtain ⟨u,h,ud⟩ := mem_image.mp (show d ∈ C.image c by
      rw [colors s hc e.xl]; exact mem_erase.mpr ⟨dx,mem_sdiff.mpr ⟨dr,ds⟩⟩)
    exact unique u (mem_filter.mpr ⟨(mem_filter.mp (hc.sub h)).1,ud.symm ▸ dp⟩)
      (hc.left u h) ud ▸ h
  let T : Finset V := {x,y,z,w}
  have adj (u) (ut : u ∈ T) : G.Adj v u := by
    simp only [T,mem_insert,mem_singleton] at ut
    rcases ut with rfl|rfl|rfl|rfl
    · exact (ha.left v hv).symm
    · exact (ha.right v hv).symm
    · exact (hb.right v vb).symm
    exact (hc.right v vc).symm
  have sub : T ⊆ L := by
    have xp := (mem_filter.mp a.xl).2
    have zl : z ∈ L := mem_filter.mpr ⟨(mem_filter.mp b.yl).1,eqz.symm ▸ xp⟩
    have wl : w ∈ L := mem_filter.mpr ⟨(mem_filter.mp e.yl).1,eqw.symm ▸ xp⟩
    exact insert_subset a.xl (insert_subset a.yl (insert_subset zl (singleton_subset_iff.mpr wl)))
  have high : 7 ≤ degIn G L v := by
    have dis : Disjoint T (A.erase v) := by
      refine disjoint_left.mpr ?_
      intro u ut um
      have hit := ha.left _ (mem_erase.mp um).2
      simp only [T,mem_insert,mem_singleton] at ut
      rcases ut with rfl|rfl|rfl|rfl
      · exact hit.ne rfl
      · exact a.nonadj hit
      · exact b.nonadj hit
      · exact e.nonadj hit
    have n : T.card = 4 := by simp [T,a.xy,b.xy,e.xy,yz,yw,zw]
    have t := le_degIn_of_subset (G := G) (v := v)
      (union_subset sub ((erase_subset v A).trans ha.sub)) (by
        intro u h
        rcases mem_union.mp h with m|m
        · exact adj _ m
        exact ha.four.isClique hv (mem_erase.mp m).2 (mem_erase.mp m).1.symm)
    rwa [card_union_of_disjoint dis,n,card_erase_of_mem hv,ha.four.card_eq] at t
  let D := range 8 \ P
  have n : D.card = 5 := by unfold D; rw [card_sdiff_of_subset k.sub,card_range,k.size]
  have vr (u) (ul : u ∈ L.erase v) := (mem_filter.mp (mem_erase.mp ul).2).1
  have miss (u) (h : u ∈ anchors G (L.erase v) x) : c u ≠ d := fun ud =>
    (mem_erase.mp (mem_anchors.mp h).1).1
      (unique _ (mem_erase.mp (mem_anchors.mp h).1).2 (mem_anchors.mp h).2 ud)
  obtain ⟨_,pr⟩ := update_proper (fun u ul => k.good.1 _ (vr u ul))
    (fun u ul w wl => k.good.2 _ (vr u ul) _ (vr w wl)) (mem_range.mp dr) miss
  have ok (u) (h : u ∈ L.erase v) : Function.update c x d u ∈ D := by
    by_cases ux : u = x
    · subst u
      rw [Function.update_self]
      exact mem_sdiff.mpr ⟨dr,dp⟩
    rw [Function.update_of_ne ux]
    exact mem_sdiff.mpr ⟨mem_range.mpr (k.good.1 u (vr u h)),(mem_filter.mp (mem_erase.mp h).2).2⟩
  have eq := off_color a (ha.sub hv) (ha.left v hv).ne.symm (ha.right v hv).ne.symm high n ok pr
  rw [Function.update_self,Function.update_of_ne a.xy.symm,eqy] at eq
  exact dx eq

end V5.A.Triad

end

/-! ## Exchange.B.Layers -/

section
namespace V5.B.Layers

open Finset SimpleGraph BK9 BK9.Reverse BK9.K6Free BK9.MuleLists BK9.Hyper V5.Questions
open V5.B.Pins V5.B.Palette V5.A.Triad V5.C.Binding V5.C.Spectrum

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q L F K S T : Finset V} {x y z w v i j a₀ : V} {c g : V → ℕ}
  {P R U : Finset ℕ} {a b : ℕ}

structure Project (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (n : ℕ) : Prop where
  bad : ¬ ColOn G L n
  hole : (removable G L n).Nonempty
  cap : ∀ u ∈ removable G L n, degIn G L u ≤ n+1
  free : ∀ K ⊆ L, ¬ G.IsNClique (n+1) K

noncomputable def dense (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :=
  (removable G L 6).filter fun v => degIn G L v = 7

theorem star (h : Project G L 6) :
    ∃ p ∈ dense G L, 3 ≤ degIn G (dense G L) p := by
  by_contra! no
  have rem {v} : Rem (edgeFam G L) 6 v ↔ v ∈ removable G L 6 := by
    rw [Rem,del_edgeFam,hcol_edgeFam_iff (by decide),mem_removable]
    exact ⟨fun k => ⟨by_contra (fun n => h.bad (by rwa [erase_eq_of_notMem n] at k)),k⟩,And.right⟩
  have hi {v} (u : HighSix (edgeFam G L) v) : v ∈ dense G L := by
    have i := rem.mp u.1
    exact mem_filter.mpr ⟨i,(hdeg_edgeFam (mem_removable.mp i).1).symm.trans u.2⟩
  have hyp : SixInput (edgeFam G L) := by
    obtain ⟨v,hv⟩ := h.hole
    refine ⟨wf_edgeFam _,fun e => h.bad (colOn_of_hcol_edgeFam e),⟨v,rem.mpr hv⟩,?_,?_⟩
    · intro u r
      rw [hdeg_edgeFam (mem_removable.mp (rem.mp r)).1]
      exact h.cap _ (rem.mp r)
    intro p x y z hp hx hy hz px py pz xy xz yz
    have sub : ({x,y,z} : Finset V) ⊆ anchors G (dense G L) p :=
      insert_subset (mem_anchors.mpr ⟨hi hx,(oadj_edgeFam_iff.mp px).2.2⟩)
        (insert_subset (mem_anchors.mpr ⟨hi hy,(oadj_edgeFam_iff.mp py).2.2⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hi hz,(oadj_edgeFam_iff.mp pz).2.2⟩)))
    have e := (card_le_card sub).trans_lt (no p (hi hp))
    rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz] at e
    exact absurd e (by decide)
  obtain ⟨K,n,k⟩ := Six.six V _ hyp
  apply h.free K _ ⟨fun _ f _ g ne => (pair_mem_edgeFam.mp (k _ f _ g ne)).2.2,n⟩
  intro v hv
  obtain ⟨u,hu,uv⟩ := exists_mem_ne (show 1 < K.card by omega) v
  exact (pair_mem_edgeFam.mp (k v hv u hu uv.symm)).1

structure Core (G : SimpleGraph V) (L : Finset V) (x y : V) (K : Finset V) : Prop where
  sub : K ⊆ L
  four : G.IsNClique 4 K
  left : ∀ v ∈ K, G.Adj x v
  right : ∀ v ∈ K, G.Adj y v

omit [Fintype V] [DecidableEq V] in
theorem Core.subx (h : Core G L x y K) : K ⊆ anchors G L x :=
  fun _ r => mem_anchors.mpr ⟨h.sub r,h.left _ r⟩

omit [DecidableRel G.Adj] in
theorem coreColors (k : Cut G Q c P) (b : Core G (back Q c P) x y K)
    (xl : x ∈ back Q c P) :
    K.image c = (range 8 \ P).erase (c x) := by
  have inj : Set.InjOn c (K : Set V) := by
    intro i hi j hj eq
    exact by_contra fun ne => k.good.2 i (mem_filter.mp (b.sub hi)).1
      j (mem_filter.mp (b.sub hj)).1 (b.four.isClique hi hj ne) eq
  apply eq_of_subset_of_card_le
  · intro d h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨vr,vp⟩ := mem_filter.mp (b.sub hv)
    exact mem_erase.mpr ⟨(k.good.2 x (mem_filter.mp xl).1 v vr (b.left v hv)).symm,
      mem_sdiff.mpr ⟨mem_range.mpr (k.good.1 v vr),vp⟩⟩
  have h : c x ∈ range 8 \ P := mem_sdiff.mpr
    ⟨mem_range.mpr (k.good.1 _ (mem_filter.mp xl).1),(mem_filter.mp xl).2⟩
  rw [card_image_of_injOn inj,b.four.card_eq,card_erase_of_mem h,card_sdiff_of_subset k.sub,
    k.size,card_range]

theorem three {S : Finset ℕ} (k : Cut G Q c P) (r : Cut G Q c R) (s : Cut G Q c S)
    (a : Bond G Q c P x y) (b : Bond G Q c R x z) (e : Bond G Q c S x w)
    (small : (P ∪ R ∪ S).card ≤ 5)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (eqy : c y = c x) (eqz : c z = c x) (eqw : c w = c x)
    (ha' : ∃ K, Core G (back Q c P) x y K)
    (hb' : ∃ K, Core G (back Q c R) x z K)
    (hc' : ∃ K, Core G (back Q c S) x w K) : False := by
  obtain ⟨A,ha⟩ := ha'
  obtain ⟨B,hb⟩ := hb'
  obtain ⟨C,hc⟩ := hc'
  let L := back Q c P
  let N := anchors G L x \ A
  have ns : N.card ≤ 1 := by
    unfold N
    rw [card_sdiff_of_subset ha.subx,ha.four.card_eq]
    have m : (anchors G (back Q c P) x).card ≤ 5 := a.dx
    omega
  obtain ⟨d,dr,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (c x) (P ∪ R ∪ S ∪ N.image c)).card < (range 8).card by
      have := card_union_le (P ∪ R ∪ S) (N.image c)
      have := card_insert_le (c x) (P ∪ R ∪ S ∪ N.image c)
      have := card_image_le (s := N) (f := c)
      rw [card_range]
      omega)
  simp only [mem_insert,mem_union,not_or] at miss
  obtain ⟨dx,⟨⟨dp,dq⟩,ds⟩,dn⟩ := miss
  obtain ⟨v,hv,cv⟩ := mem_image.mp (show d ∈ A.image c by
    rw [coreColors k ha a.xl]; exact mem_erase.mpr ⟨dx,mem_sdiff.mpr ⟨dr,dp⟩⟩)
  have unique (u) (ul : u ∈ L) (ad : G.Adj x u) (cu : c u = d) : u = v := by
    have m : u ∈ A := by_contra fun n => dn (mem_image.mpr
      ⟨u,mem_sdiff.mpr ⟨mem_anchors.mpr ⟨ul,ad⟩,n⟩,cu⟩)
    exact by_contra fun ne => k.good.2 u (mem_filter.mp ul).1 v (mem_filter.mp (ha.sub hv)).1
      (ha.four.isClique m hv ne) (cu.trans cv.symm)
  have vb : v ∈ B := by
    obtain ⟨u,h,ud⟩ := mem_image.mp (show d ∈ B.image c by
      rw [coreColors r hb b.xl]; exact mem_erase.mpr ⟨dx,mem_sdiff.mpr ⟨dr,dq⟩⟩)
    exact unique u (mem_filter.mpr ⟨(mem_filter.mp (hb.sub h)).1,ud.symm ▸ dp⟩)
      (hb.left u h) ud ▸ h
  have vc : v ∈ C := by
    obtain ⟨u,h,ud⟩ := mem_image.mp (show d ∈ C.image c by
      rw [coreColors s hc e.xl]; exact mem_erase.mpr ⟨dx,mem_sdiff.mpr ⟨dr,ds⟩⟩)
    exact unique u (mem_filter.mpr ⟨(mem_filter.mp (hc.sub h)).1,ud.symm ▸ dp⟩)
      (hc.left u h) ud ▸ h
  let T : Finset V := {x,y,z,w}
  have adj (u) (ut : u ∈ T) : G.Adj v u := by
    simp only [T,mem_insert,mem_singleton] at ut
    rcases ut with rfl|rfl|rfl|rfl
    · exact (ha.left v hv).symm
    · exact (ha.right v hv).symm
    · exact (hb.right v vb).symm
    exact (hc.right v vc).symm
  have sub : T ⊆ L := by
    have xp := (mem_filter.mp a.xl).2
    have zl : z ∈ L := mem_filter.mpr ⟨(mem_filter.mp b.yl).1,eqz.symm ▸ xp⟩
    have wl : w ∈ L := mem_filter.mpr ⟨(mem_filter.mp e.yl).1,eqw.symm ▸ xp⟩
    exact insert_subset a.xl (insert_subset a.yl (insert_subset zl (singleton_subset_iff.mpr wl)))
  have high : 7 ≤ degIn G L v := by
    have dis : Disjoint T (A.erase v) := by
      refine disjoint_left.mpr ?_
      intro u ut um
      have hit := ha.left _ (mem_erase.mp um).2
      simp only [T,mem_insert,mem_singleton] at ut
      rcases ut with rfl|rfl|rfl|rfl
      · exact hit.ne rfl
      · exact a.nonadj hit
      · exact b.nonadj hit
      · exact e.nonadj hit
    have n : T.card = 4 := by simp [T,a.xy,b.xy,e.xy,yz,yw,zw]
    have t := le_degIn_of_subset (G := G) (v := v)
      (union_subset sub ((erase_subset v A).trans ha.sub)) (by
        intro u h
        rcases mem_union.mp h with m|m
        · exact adj _ m
        exact ha.four.isClique hv (mem_erase.mp m).2 (mem_erase.mp m).1.symm)
    rwa [card_union_of_disjoint dis,n,card_erase_of_mem hv,ha.four.card_eq] at t
  let D := range 8 \ P
  have n : D.card = 5 := by unfold D; rw [card_sdiff_of_subset k.sub,card_range,k.size]
  have vr (u) (ul : u ∈ L.erase v) := (mem_filter.mp (mem_erase.mp ul).2).1
  have miss (u) (h : u ∈ anchors G (L.erase v) x) : c u ≠ d := fun ud =>
    (mem_erase.mp (mem_anchors.mp h).1).1
      (unique _ (mem_erase.mp (mem_anchors.mp h).1).2 (mem_anchors.mp h).2 ud)
  obtain ⟨_,pr⟩ := update_proper (fun u ul => k.good.1 _ (vr u ul))
    (fun u ul w wl => k.good.2 _ (vr u ul) _ (vr w wl)) (mem_range.mp dr) miss
  have ok (u) (h : u ∈ L.erase v) : Function.update c x d u ∈ D := by
    by_cases ux : u = x
    · subst u
      rw [Function.update_self]
      exact mem_sdiff.mpr ⟨dr,dp⟩
    rw [Function.update_of_ne ux]
    exact mem_sdiff.mpr ⟨mem_range.mpr (k.good.1 u (vr u h)),(mem_filter.mp (mem_erase.mp h).2).2⟩
  have eq := off_color a (ha.sub hv) (ha.left v hv).ne.symm (ha.right v hv).ne.symm high n ok pr
  rw [Function.update_self,Function.update_of_ne a.xy.symm,eqy] at eq
  exact dx eq

variable {J : SimpleGraph V} [DecidableRel J.Adj] {n : ℕ}

structure Seal (G J : SimpleGraph V) (Q : Finset V) (c : V → ℕ) (P : Finset ℕ)
    (x y j : V) (a n : ℕ) : Prop where
  good : Good G c (univ \ Q)
  sub : P ⊆ range 8
  count : P.card + n = 8
  ap : a ∈ P
  jq : j ∈ Q
  xl : x ∈ back Q c P
  yl : y ∈ back Q c P
  px : Port G Q x
  py : Port G Q y
  nx : ¬ G.Adj j x
  ny : ¬ G.Adj j y
  adj : ∀ v w, J.Adj v w ↔ G.Adj v w ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x)
  lock : Lock G Q c P j a x y

omit [DecidableRel J.Adj] in
theorem Seal.paint (t : Seal G J Q c P x y j a n) {D : Finset V}
    (size : D.card ≤ 1) {b : ℕ} (bp : b ∈ P)
    (free : ∀ v ∈ D, b ∉ seen G c (front Q c P) v)
    (avoid : ∀ v ∈ D, G.Adj j v → b ≠ a) :
    ¬ ColOn J (back Q c P \ D) n := by
  rintro ⟨d,h,p⟩
  let H := front Q c P
  let L := back Q c P
  let B := range 8 \ P
  have sz : B.card = n := by unfold B; rw [card_sdiff_of_subset t.sub,card_range]; have := t.count; omega
  let e (v) (m : v ∈ L \ D) : Fin B.card := ⟨d v, by rw [sz]; exact h _ m⟩
  let f := fun v => if l : v ∈ L \ D then (B.equivFin.symm (e v l)).val
    else if v ∈ H then c v else b
  have onB (v) (m : v ∈ L \ D) : f v ∈ B := by
    simp only [f,dite_eq_left m]; exact Subtype.property _
  have onH (v) (m : v ∈ H) : f v = c v := by
    have no : v ∉ L \ D := fun i => (mem_filter.mp (mem_sdiff.mp i).1).2 (mem_filter.mp m).2
    simp only [f,dite_eq_right no,ite_eq_left m]
  have onD (v) (m : v ∈ L) (i : v ∈ D) : f v = b := by
    have no : v ∉ H := fun r => (mem_filter.mp m).2 (mem_filter.mp r).2
    simp [f,no,i]
  have part (v) (m : v ∈ univ \ Q) : v ∈ H ∨ v ∈ L := by
    by_cases u : c v ∈ P
    · exact .inl (mem_filter.mpr ⟨m,u⟩)
    exact .inr (mem_filter.mpr ⟨m,u⟩)
  have moved (v) (m : v ∈ L) (i : f v ∈ P) : v ∈ D :=
    by_contra fun u => (mem_sdiff.mp (onB v (mem_sdiff.mpr ⟨m,u⟩))).2 i
  have hp (v) (m : v ∈ H) : f v ∈ P := (onH v m).symm ▸ (mem_filter.mp m).2
  have stay (v) (m : v ∈ L) (d : v ∈ D) (w) (i : w ∈ univ \ Q) (vw : G.Adj v w) :
      f v ≠ f w := by
    rw [onD v m d]
    intro eq
    rcases part _ i with wh|wl
    · exact free _ d (mem_seen.mpr ⟨w,wh,vw,(onH w wh).symm.trans eq.symm⟩)
    exact vw.ne (card_le_one.mp size _ d _ (moved w wl (eq ▸ bp)))
  have diff (v) (m : v ∈ L \ D) (w) (i : w ∈ L \ D) (vw : J.Adj v w) :
      f v ≠ f w := by
    intro eq
    simp only [f,dite_eq_left m,dite_eq_left i] at eq
    exact p _ m _ i vw (congrArg Fin.val (B.equivFin.symm.injective (Subtype.ext eq)))
  have ch : Changes G Q c P j a f := by
    refine ⟨⟨?_,?_⟩,onH,fun v m i w r l => card_le_one.mp size _ (moved v m i) _ (moved w r l),?_⟩
    · intro v i
      rcases part _ i with vh|vl
      · exact mem_range.mp (t.sub (hp v vh))
      by_cases l : v ∈ D
      · rw [onD v vl l]; exact mem_range.mp (t.sub bp)
      exact mem_range.mp (mem_sdiff.mp (onB v (mem_sdiff.mpr ⟨vl,l⟩))).1
    · intro v i w r vw eq
      rcases part _ i with vh|vl
      · rcases part _ r with wh|wl
        · rw [onH v vh,onH w wh] at eq
          exact t.good.2 _ i _ r vw eq
        exact stay _ wl (moved w wl (eq ▸ hp v vh)) _ i vw.symm eq.symm
      by_cases vd : v ∈ D
      · exact stay _ vl vd _ r vw eq
      have no : f v ∉ P := fun i' => vd (moved v vl i')
      rcases part _ r with wh|wl
      · exact no (eq.symm ▸ hp w wh)
      have wd : w ∉ D := fun u => no (eq.symm ▸ ((onD w wl u).symm ▸ bp))
      exact diff v (mem_sdiff.mpr ⟨vl,vd⟩) w (mem_sdiff.mpr ⟨wl,wd⟩)
        ((t.adj _ _).mpr (.inl vw)) eq
    · intro v m ad eq
      have vd := moved v m (eq.symm ▸ t.ap)
      exact avoid _ vd ad ((onD _ m vd).symm.trans eq)
  obtain ⟨xo,yo,e⟩ := t.lock _ ch
  exact diff x (mem_sdiff.mpr ⟨t.xl,fun d => xo ((onD x t.xl d).symm ▸ bp)⟩)
    y (mem_sdiff.mpr ⟨t.yl,fun d => yo ((onD y t.yl d).symm ▸ bp)⟩)
    ((t.adj _ _).mpr (by simp)) e

omit [DecidableRel J.Adj] in
theorem Seal.bad (t : Seal G J Q c P x y j a n) : ¬ ColOn J (back Q c P) n := by
  simpa using t.paint (D := ∅) (by simp) t.ap (by simp) (by simp)

theorem Seal.bound (t : Seal G J Q c P x y j a n)
    (r : v ∈ removable J (back Q c P) n) : degIn J (back Q c P) v + P.card ≤ G.degree v := by
  let H := front Q c P
  let L := back Q c P
  let W := seen G c H v
  let d := if G.Adj j v then 1 else 0
  have vis : P.card ≤ degIn G H v + d := by
    have le : W.card ≤ degIn G H v := card_seen_le ..
    have occ (b) (h : b ∈ P) (u : G.Adj j v → b ≠ a) : b ∈ W := by
      by_contra w
      have bad := t.paint (D := {v}) (by simp) h (by simpa using w) (by simpa using u)
      exact bad (by simpa [sdiff_singleton_eq_erase] using (mem_removable.mp r).2)
    unfold d
    split
    · have sub : P ⊆ insert a W := by
        intro b h
        by_cases e : b = a
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (occ _ h (fun _ => e))
      exact (card_le_card sub).trans ((card_insert_le ..).trans (by omega))
    · exact (card_le_card (show P ⊆ W from fun b h => occ b h (by intro; contradiction))).trans le
  have side : degIn J L v + d ≤ degIn G L v + degIn G Q v := by
    have hit (e : Port G Q v) : 1 ≤ degIn G Q v := by
      obtain ⟨i,m,k⟩ := e; exact degIn_pos_iff.mpr ⟨_,m,k.symm⟩
    by_cases vx : v = x
    · subst v
      have le := card_le_card (show anchors J L x ⊆ insert y (anchors G L x) from by
        intro w h
        obtain ⟨wl,e⟩ := mem_anchors.mp h
        simp only [mem_insert,mem_anchors]
        have := (t.adj _ _).mp e; grind)
      simp only [d,t.nx,ite_false,add_zero]
      exact le.trans ((card_insert_le ..).trans (Nat.add_le_add_left (hit t.px) _))
    by_cases vy : v = y
    · subst v
      have le := card_le_card (show anchors J L y ⊆ insert x (anchors G L y) from by
        intro w h
        obtain ⟨wl,e⟩ := mem_anchors.mp h
        simp only [mem_insert,mem_anchors]
        have := (t.adj _ _).mp e; grind)
      simp only [d,t.ny,ite_false,add_zero]
      exact le.trans ((card_insert_le ..).trans (Nat.add_le_add_left (hit t.py) _))
    apply Nat.add_le_add
    · exact card_le_card (show anchors J L v ⊆ anchors G L v from by
        intro w h
        obtain ⟨wl,e⟩ := mem_anchors.mp h
        exact mem_anchors.mpr ⟨wl,((t.adj _ _).mp e).resolve_right (by grind)⟩)
    unfold d
    split
    · exact hit ⟨j,t.jq,by assumption⟩
    exact Nat.zero_le _
  have part : H ∪ L = univ \ Q := by ext; simp [H,L,front,back]; tauto
  have dj : Disjoint H L := disjoint_left.mpr fun _ i w => (mem_filter.mp w).2 (mem_filter.mp i).2
  have sum := degIn_union (G := G) (v := v) dj
  have s := degIn_union (G := G) (v := v) (show Disjoint (univ \ Q) Q from sdiff_disjoint)
  rw [sdiff_union_of_subset (subset_univ Q),degIn_univ,← part,sum] at s
  change degIn J L v + P.card ≤ G.degree v
  omega

omit [DecidableRel J.Adj] [DecidableRel G.Adj] in
theorem Seal.col (t : Seal G J Q c P x y j a n) : ColOn G (back Q c P) n := by
  refine encode (c := c) (P := range 8 \ P) ?_ ?_
    (fun _ i _ r => t.good.2 _ (mem_filter.mp i).1 _ (mem_filter.mp r).1)
  · rw [card_sdiff_of_subset t.sub,card_range]; have := t.count; omega
  intro v m
  exact mem_sdiff.mpr ⟨mem_range.mpr (t.good.1 _ (mem_filter.mp m).1),(mem_filter.mp m).2⟩

theorem Seal.project (t : Seal G J Q c P x y j a n) (m : Minimum G) (xy : x ≠ y)
    (s : P ⊆ R) (r : R.card = 3) (no : ¬ ∃ K, Core G (back Q c R) x y K) :
    Project J (back Q c P) n := by
  have hole : x ∈ removable J (back Q c P) n := by
    obtain ⟨f,b,p⟩ := t.col
    refine mem_removable.mpr ⟨t.xl,f,fun _ i => b _ (mem_erase.mp i).2,?_⟩
    intro v i u j h
    apply p _ (mem_erase.mp i).2 _ (mem_erase.mp j).2
    exact ((t.adj v u).mp h).resolve_right (by
      have := (mem_erase.mp i).1
      have := (mem_erase.mp j).1
      grind)
  refine ⟨t.bad,⟨x,hole⟩,fun v h => ?_,?_⟩
  · have := (t.bound h).trans (m.degree_le v)
    have := t.count
    omega
  intro D sub k
  let L := back Q c P
  have rep : ¬ Set.InjOn c ↑D := by
    intro i
    have h := card_le_card_of_injOn (s := D) (t := range 8 \ P) c
      (fun _ u => mem_sdiff.mpr ⟨mem_range.mpr (t.good.1 _ (mem_filter.mp (sub u)).1),
        (mem_filter.mp (sub u)).2⟩) i
    rw [k.card_eq,card_sdiff_of_subset t.sub,card_range] at h
    have := t.count
    omega
  have both : x ∈ D ∧ y ∈ D := by
    by_contra l
    apply rep
    intro v i u h e
    by_contra vu
    have := (t.adj _ _).mp (k.isClique i h vu)
    change v ∈ D at i
    change u ∈ D at h
    exact t.good.2 _ (mem_filter.mp (sub i)).1 _ (mem_filter.mp (sub h)).1
      (this.resolve_right (by grind)) e
  let K := (D.erase x).erase y
  have kd : K ⊆ D := (erase_subset ..).trans (erase_subset ..)
  have cv (v) (i : v ∈ K) (u) (h : u ∈ D) (ne : u ≠ v) : G.Adj u v := by
    obtain ⟨vy,l⟩ := mem_erase.mp i
    have vx := (mem_erase.mp l).1
    exact ((t.adj _ _).mp (k.isClique h (kd i) ne)).resolve_right (by grind)
  have cl : CliqueOn G K := fun _ i _ u e => cv _ u _ (kd i) e
  have lost : (K \ back Q c R).card ≤ (R \ P).card := by
    refine card_le_card_of_injOn c ?_ ?_
    · intro v i
      obtain ⟨h,n⟩ := mem_sdiff.mp i
      obtain ⟨ext,cp⟩ := mem_filter.mp (sub (kd h))
      exact mem_sdiff.mpr ⟨by_contra (fun u => n (mem_filter.mpr ⟨ext,u⟩)),cp⟩
    intro u i v h eq
    have iu := (mem_sdiff.mp i).1
    have iv := (mem_sdiff.mp h).1
    exact by_contra fun ne => t.good.2 _ (mem_filter.mp (sub (kd iu))).1
      _ (mem_filter.mp (sub (kd iv))).1 (cl u iu v iv ne) eq
  have big : 4 ≤ (K ∩ back Q c R).card := by
    have e := card_sdiff_add_card_inter K (back Q c R)
    rw [card_sdiff_of_subset s,r] at lost
    have sz : K.card = n+1-1-1 := by
      unfold K
      rw [card_erase_of_mem (mem_erase.mpr ⟨xy.symm,both.2⟩),card_erase_of_mem both.1,k.card_eq]
    have := t.count
    have h := card_le_card s
    omega
  obtain ⟨W,ws,wn⟩ := exists_subset_card_eq big
  have wk := ws.trans inter_subset_left
  exact no ⟨W,ws.trans inter_subset_right,⟨fun _ i _ h => cl _ (wk i) _ (wk h),wn⟩,
    fun v i => cv v (wk i) x both.1 (mem_erase.mp (mem_erase.mp (wk i)).2).1.symm,
    fun v i => cv v (wk i) y both.2 (mem_erase.mp (wk i)).1.symm⟩

theorem Seal.full (t : Seal G J Q c P x y j a 6) (m : Minimum G)
    (h : v ∈ dense J (back Q c P)) : G.degree v = 9 := by
  obtain ⟨rem,deg⟩ := mem_filter.mp h
  have := t.bound rem
  have := t.count
  have := m.degree_le v
  omega

structure DoubleCut (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (Q : Finset V) (g : V → ℕ) (P R : Finset ℕ) (x y j : V) : Prop where
  nest : P ⊆ R
  two : P.card = 2
  three : R.card = 3
  distinct : x ≠ y
  nonadjacent : ¬ G.Adj x y
  left : ∃ a, Seal G J Q g P x y j a 6
  right : ∃ a, Seal G J Q g R x y j a 5
  six : Project J (back Q g P) 6
  five : BK9.F.Projected J (back Q g R)
  full : ∀ v ∈ dense J (back Q g P), G.degree v = 9
  branch : ∃ p ∈ dense J (back Q g P), 3 ≤ degIn J (dense J (back Q g P)) p

theorem doubleCut {k : V} (m : Minimum G) (q : G.IsNClique 8 Q) (r : Frame G Q S T g b j)
    (it : i ∈ T) (kt : k ∈ T) (ik : i ≠ k)
    (ix : x ∈ anchors G (univ \ Q) i) (ky : y ∈ anchors G (univ \ Q) k)
    (xb : g x = b) (yb : g y = b) (cut : Cut G Q g R) (br : b ∉ R)
    (li : (seen G g (univ \ Q) i).erase b ⊆ R)
    (lk : (seen G g (univ \ Q) k).erase b ⊆ R)
    (no : ¬ ∃ K, Core G (back Q g R) x y K) :
    ∃ P, ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), DoubleCut G J Q g P R x y j := by
  classical
  have iq := hit_sub (r.spec.sub (r.sub it))
  have kq := hit_sub (r.spec.sub (r.sub kt))
  have bound (v) (vt : v ∈ T) : ((seen G g (univ \ Q) v).erase b).card ≤ 1 := by
    obtain ⟨vq,bm⟩ := mem_filter.mp (r.spec.sub (r.sub vt))
    rw [card_erase_of_mem bm]
    have := width (g := g) m q vq
    omega
  obtain ⟨P,s,pr,p2⟩ := exists_subsuperset_card_eq (union_subset li lk)
    ((card_union_le ..).trans (Nat.add_le_add (bound i it) (bound k kt)))
    (show 2 ≤ R.card by rw [cut.size]; decide)
  let J := G ⊔ edge x y
  have xy : x ≠ y := fun e => separate m q iq kq ik ix (e.symm ▸ (mem_anchors.mp ky).2)
  have adj (v w) : J.Adj v w ↔ G.Adj v w ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
    unfold J
    rw [sup_adj,edge_adj]
    grind
  have build {U : Finset ℕ} (su : P ⊆ U) (ur : U ⊆ R) (n : ℕ) (num : U.card + n = 8) :
      ∃ a, Seal G J Q g U x y j a n := by
    have bu : b ∉ U := fun h => br (ur h)
    obtain ⟨a,au,pick⟩ : ∃ a ∈ U, ∀ c ∈ U, 6 ≤ (hits G Q g c).card → c = a := by
      by_cases e : ∃ a ∈ U, 6 ≤ (hits G Q g a).card
      · obtain ⟨a,h,l⟩ := e
        exact ⟨a,h,fun c u d => V5.C.Spectrum.unique m q
          (r.spec.many.trans (card_le_card r.spec.sub)) d l
          (fun e => bu (e ▸ u)) (fun e => bu (e ▸ h))⟩
      obtain ⟨a,h⟩ := card_pos.mp (show 0 < P.card by omega)
      exact ⟨a,su h,fun c u d => (e ⟨c,u,d⟩).elim⟩
    have other {w v} (wt : w ∈ T) (wv : v ∈ anchors G (univ \ Q) w) (vb : g v = b)
        (l : (seen G g (univ \ Q) w).erase b ⊆ P) :
        ∀ u ∈ anchors G (univ \ Q) w, u ≠ v → g u ∈ U := by
      intro u hu ne
      exact su (l (mem_erase.mpr ⟨fun e => ne (r.spec.inj _ (r.sub wt) hu wv (e.trans vb.symm)),
        mem_image_of_mem g hu⟩))
    exact ⟨a,r.spec.good,ur.trans cut.sub,num,au,r.jq,
      mem_filter.mpr ⟨(mem_anchors.mp ix).1,by rw [xb]; exact bu⟩,
      mem_filter.mpr ⟨(mem_anchors.mp ky).1,by rw [yb]; exact bu⟩,
      ⟨i,iq,(mem_anchors.mp ix).2⟩,⟨k,kq,(mem_anchors.mp ky).2⟩,
      separate m q iq r.jq (fun e => r.js (e ▸ it)) ix,
      separate m q kq r.jq (fun e => r.js (e ▸ kt)) ky,adj,
      r.lock m q bu au pick ik it kt (other it ix xb (subset_union_left.trans s))
        (other kt ky yb (subset_union_right.trans s))⟩
  obtain ⟨a,left⟩ := build Subset.rfl pr 6 (by omega)
  obtain ⟨d,right⟩ := build pr Subset.rfl 5 (by rw [cut.size])
  have six := left.project m xy pr cut.size no
  have five := right.project m xy Subset.rfl cut.size no
  exact ⟨P,J,_,pr,p2,cut.size,xy,(r.tie m q cut br ik it kt ix ky xb yb li lk).nonadj,
    ⟨a,left⟩,⟨d,right⟩,six,⟨five.bad,five.hole,five.cap,five.free⟩,fun _ => left.full m,star six⟩

theorem atRow (m : Minimum G) (q : G.IsNClique 8 Q) (r : Frame G Q S T g b j)
    (it : i ∈ T) :
    ∃ k ∈ T, i ≠ k ∧ ∃ x ∈ anchors G (univ \ Q) i, ∃ y ∈ anchors G (univ \ Q) k,
      g x = b ∧ g y = b ∧ ∃ P R, ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
        DoubleCut G J Q g P R x y j := by
  obtain ⟨k,l,p,kl,kp,lp,eq⟩ := card_eq_three.mp (show (T.erase i).card = 3 by
    rw [card_erase_of_mem it,r.size])
  obtain ⟨ki,kt⟩ := mem_erase.mp (show k ∈ T.erase i by rw [eq]; simp)
  obtain ⟨li,lt⟩ := mem_erase.mp (show l ∈ T.erase i by rw [eq]; simp)
  obtain ⟨pi,pt⟩ := mem_erase.mp (show p ∈ T.erase i by rw [eq]; simp)
  let A := fun w => (seen G g (univ \ Q) w).erase b
  let H := (range 8).erase b
  have hn : 3 ≤ H.card := by
    unfold H
    by_cases h : b ∈ range 8
    · rw [card_erase_of_mem h,card_range]; decide
    rw [erase_eq_of_notMem h,card_range]; decide
  have info (w) (wt : w ∈ T) : A w ⊆ H ∧ (A w).card ≤ 1 ∧
      ∃ v ∈ anchors G (univ \ Q) w, g v = b := by
    obtain ⟨wq,hb⟩ := mem_filter.mp (r.spec.sub (r.sub wt))
    refine ⟨?_,?_,mem_image.mp hb⟩
    · intro a ha
      obtain ⟨ab,av⟩ := mem_erase.mp ha
      obtain ⟨v,vr,_,rfl⟩ := mem_seen.mp av
      exact mem_erase.mpr ⟨ab,mem_range.mpr (r.spec.good.1 _ vr)⟩
    unfold A
    rw [card_erase_of_mem hb]
    have := width (g := g) m q wq
    omega
  obtain ⟨si,ni,x,ix,xb⟩ := info _ it
  obtain ⟨sk,nk,y,ky,yb⟩ := info _ kt
  obtain ⟨sl,nl,z,lz,zb⟩ := info _ lt
  obtain ⟨sp,np,w,pw,wb⟩ := info _ pt
  obtain ⟨P,sP,ph,p3⟩ := exists_subsuperset_card_eq (union_subset (union_subset si sk) sl)
    (by have := card_union_le (A i ∪ A k) (A l); have := card_union_le (A i) (A k); omega :
      (A i ∪ A k ∪ A l).card ≤ 3) hn
  obtain ⟨U,u,up,u2⟩ := exists_subsuperset_card_eq
    (show A i ⊆ P from subset_union_left.trans (subset_union_left.trans sP))
    (by omega : (A i).card ≤ 2) (by omega)
  obtain ⟨R,sR,rh,r3⟩ := exists_subsuperset_card_eq (union_subset (up.trans ph) sp)
    ((card_union_le ..).trans (by omega : U.card + (A p).card ≤ 3)) hn
  have diff : (P \ R).card ≤ 1 := by
    have e := card_sdiff_add_card_inter P R
    have := card_le_card (subset_inter up (subset_union_left.trans sR))
    omega
  have bp : b ∉ P := fun h => (mem_erase.mp (ph h)).1 rfl
  have br : b ∉ R := fun h => (mem_erase.mp (rh h)).1 rfl
  have cp : Cut G Q g P := ⟨r.spec.good,ph.trans (erase_subset ..),p3⟩
  have cr : Cut G Q g R := ⟨r.spec.good,rh.trans (erase_subset ..),r3⟩
  have neq {v t d e} (vt : v ∈ T) (dt : d ∈ T) (vd : v ≠ d)
      (h : t ∈ anchors G (univ \ Q) v) (g : e ∈ anchors G (univ \ Q) d) : t ≠ e :=
    fun he => separate m q (hit_sub (r.spec.sub (r.sub vt))) (hit_sub (r.spec.sub (r.sub dt)))
      vd h (he.symm ▸ (mem_anchors.mp g).2)
  have ai := u.trans up
  have ak := subset_union_right.trans (subset_union_left.trans sP)
  have al := subset_union_right.trans sP
  have bi := u.trans (subset_union_left.trans sR)
  have bp' := subset_union_right.trans sR
  by_cases c₁ : ∃ K, Core G (back Q g P) x y K
  · by_cases c₂ : ∃ K, Core G (back Q g P) x z K
    · have small : (P ∪ P ∪ R).card ≤ 5 := by
        rw [union_self,← sdiff_union_self_eq_union]
        exact (card_union_le ..).trans (by omega)
      have no : ¬ ∃ K, Core G (back Q g R) x w K := three cp cp cr
        (r.tie m q cp bp ki.symm it kt ix ky xb yb ai ak)
        (r.tie m q cp bp li.symm it lt ix lz xb zb ai al)
        (r.tie m q cr br pi.symm it pt ix pw xb wb bi bp') small
        (neq kt lt kl ky lz) (neq kt pt kp ky pw) (neq lt pt lp lz pw)
        (yb.trans xb.symm) (zb.trans xb.symm) (wb.trans xb.symm) c₁ c₂
      obtain ⟨D,J,o,h⟩ := doubleCut m q r it pt pi.symm ix pw xb wb cr br bi bp' no
      exact ⟨p,pt,pi.symm,x,ix,w,pw,xb,wb,D,R,J,o,h⟩
    obtain ⟨D,J,o,h⟩ := doubleCut m q r it lt li.symm ix lz xb zb cp bp ai al c₂
    exact ⟨l,lt,li.symm,x,ix,z,lz,xb,zb,D,P,J,o,h⟩
  obtain ⟨D,J,o,h⟩ := doubleCut m q r it kt ki.symm ix ky xb yb cp bp ai ak c₁
  exact ⟨k,kt,ki.symm,x,ix,y,ky,xb,yb,D,P,J,o,h⟩

theorem layers (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ g b S T j, Frame G Q S T g b j ∧
      ∀ i ∈ T, ∃ k ∈ T, i ≠ k ∧ ∃ x ∈ anchors G (univ \ Q) i, ∃ y ∈ anchors G (univ \ Q) k,
        g x = b ∧ g y = b ∧ ∃ P R, ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
          DoubleCut G J Q g P R x y j := by
  obtain ⟨g,b,S,T,j,r⟩ := frame m q
  exact ⟨g,b,S,T,j,r,fun _ => atRow m q r⟩

end V5.B.Layers

end

/-! ## Exchange.B.Rings -/

section
namespace V5.B.Rings

open Finset BK9.Hyper V5.B.Ladder

variable {V : Type} [DecidableEq V] {E F : Finset (Finset V)} {N : ℕ} {S T C : Finset V}

def Has (E : Finset (Finset V)) (S : Finset V) (v : V) (d : ℕ) : Prop :=
  ∃ R ⊆ S, d ≤ R.card ∧ ∀ w ∈ R, OAdj E v w

structure Peel (E : Finset (Finset V)) (S C : Finset V) (p : V → ℕ) : Prop where
  sub : C ⊆ S
  two : ∀ v ∈ C, Has E C v 2
  above : ∀ v ∈ C, ∀ w ∈ S, p v ≤ p w → w ∈ C
  single : ∀ v ∈ S, v ∉ C → ∀ x ∈ S, ∀ y ∈ S, OAdj E v x → OAdj E v y →
    p v ≤ p x → p v ≤ p y → x = y

theorem peel (E : Finset (Finset V)) (S : Finset V) (f : V → ℕ) :
    ∃ C p, Peel E S C p ∧ ∀ x ∈ C, ∀ y ∈ C, p x ≤ p y → f x ≤ f y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases all : ∀ v ∈ S, Has E S v 2
    · exact ⟨S,f,⟨Subset.rfl,all,fun _ _ _ m _ => m,fun _ m h => (h m).elim⟩,
        fun _ _ _ _ e => e⟩
    push Not at all
    obtain ⟨v,m,a⟩ := all
    obtain ⟨C,p,s,b⟩ := ih (S.erase v) (erase_ssubset m)
    let q (x) := if x = v then 0 else p x + 1
    have up {x y} (hx : x ∈ S.erase v) (l : q x ≤ q y) : y ≠ v ∧ p x ≤ p y := by
      have ne := (mem_erase.mp hx).1
      by_cases e : y = v
      · simp [q,ne,e] at l
      exact ⟨e,by simpa [q,ne,e] using l⟩
    refine ⟨C,q,⟨s.sub.trans (erase_subset ..),s.two,?_,?_⟩,?_⟩
    · intro x hx y hy l
      obtain ⟨ne,e⟩ := up (s.sub hx) l
      exact s.above x hx y (mem_erase.mpr ⟨ne,hy⟩) e
    · intro u hu nc x hx y hy ax ay lx ly
      by_cases e : u = v
      · subst u
        by_contra ne
        exact a ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),by rw [card_pair ne],
          by simp [ax,ay]⟩
      have um := mem_erase.mpr ⟨e,hu⟩
      exact s.single u um nc _ (mem_erase.mpr ⟨(up um lx).1,hx⟩) _
        (mem_erase.mpr ⟨(up um ly).1,hy⟩) ax ay (up um lx).2 (up um ly).2
    · exact fun x hx y hy l => b x hx y hy (up (s.sub hx) l).2

theorem Peel.contains {p : V → ℕ} (s : Peel E S C p) (i : T ⊆ S)
    (k : ∀ v ∈ T, Has E T v 2) : T ⊆ C := by
  by_contra n
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr n
  obtain ⟨v,hv,b⟩ := exists_min_image (T \ C) p ⟨x,hx⟩
  obtain ⟨t,m⟩ := mem_sdiff.mp hv
  have ge (u) (a : u ∈ T) : p v ≤ p u := by
    by_cases d : u ∈ C
    · exact le_of_not_ge (fun l => m (s.above u d v (i t) l))
    exact b u (mem_sdiff.mpr ⟨a,d⟩)
  obtain ⟨R,r,h,w⟩ := k v t
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < R.card by omega)
  exact ne (s.single _ (i t) m _ (i (r hy)) _ (i (r hz))
    (w _ hy) (w _ hz) (ge _ (r hy)) (ge _ (r hz)))

open Classical in
noncomputable def H (N : ℕ) (E : Finset (Finset V)) := upper N E (verts E)

theorem mem_H {v} (_h : Limit N E) : v ∈ H N E ↔ Top N E v := by
  classical
  exact ⟨fun m => (mem_filter.mp m).2,fun m => mem_filter.mpr
    ⟨hdeg_pos_iff.mp (by rw [m.2]; omega),m⟩⟩

theorem Peel.lift {p : V → ℕ} (s : Peel E (H (N+1) E) C p) (h : Limit (N+1) E)
    (z : Side N F E (weight p) S) (a : ∀ v ∈ T, Top N F v) (b : ∀ v ∈ T, Has F T v 2) :
    T ⊆ C := by
  apply s.contains (fun _ m => (mem_H h).mpr (z.high _ (a _ m)))
  intro v hv
  obtain ⟨R,u,n,e⟩ := b _ hv
  exact ⟨R,u,n,fun _ m => (z.exactAdj _ _ (a _ hv) (a _ (u m))).mp (e _ m)⟩

theorem Peel.endpoints {p : V → ℕ} (s : Peel E (H (N+1) E) C p) (h : Limit (N+1) E)
    (highN : 5 ≤ N) (z : Side N F E (weight p) S) {x y : V} (u : Rich N F x) (v : Rich N F y)
    (a : OAdj F x y) : x ∈ C := by
  have high (i) (m : Top N F i) := (mem_H h).mpr (z.high _ m)
  have stop (i j) (m : Top N F i) (l : Top N F j) (e : OAdj F i j) (n : i ∉ C)
      (pij : p i ≤ p j) : ¬ ∃ w ∈ S, OAdj E i w := by
    rintro ⟨w,r,g⟩
    have eq := s.single i (high _ m) n j (high _ l) w ((mem_H h).mpr (z.extra _ r))
      ((z.exactAdj _ _ m l).mp e) g pij (z.order m r g)
    exact z.away _ l (eq.symm ▸ r)
  by_contra no
  have lead (i) (m : Top N F i) (e : OAdj F x i) : p x ≤ p i ∨ ∃ w ∈ S, OAdj E x w := by
    by_cases d : p x ≤ p i
    · exact .inl d
    have l := le_of_not_ge d
    have o : i ∉ C := fun m => no (s.above i m x (high x u.1) l)
    exact (z.cover x i u.1 m e).resolve_right (stop i x m u.1 e.symm o l) |> Or.inr
  have hit : ∃ w ∈ S, OAdj E x w := by
    by_contra neg
    obtain ⟨R,n,r⟩ := u.2
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < R.card by omega)
    obtain ⟨ti,ei⟩ := r i hi
    obtain ⟨tj,ej⟩ := r j hj
    exact ne (s.single _ (high _ u.1) no _ (high _ ti) _ (high _ tj)
      ((z.exactAdj _ _ u.1 ti).mp ei) ((z.exactAdj _ _ u.1 tj).mp ej)
      ((lead _ ti ei).resolve_right neg) ((lead _ tj ej).resolve_right neg))
  have l : p y ≤ p x := le_of_not_ge fun ge => stop _ _ u.1 v.1 a no ge hit
  have ny : y ∉ C := fun m => no (s.above _ m _ (high _ u.1) l)
  have bad := stop _ _ v.1 u.1 a.symm ny l
  obtain ⟨R,n,r⟩ := v.2
  obtain ⟨i,hi,ne⟩ := exists_mem_ne (show 1 < R.card by omega) x
  obtain ⟨ti,ei⟩ := r i hi
  have li : p i < p y := by
    by_contra! q
    exact ne (s.single _ (high _ v.1) ny _ (high _ ti) _ (high _ u.1)
      ((z.exactAdj _ _ v.1 ti).mp ei) ((z.exactAdj _ _ v.1 u.1).mp a.symm) q l)
  have ni : i ∉ C := fun m => ny (s.above _ m _ (high _ v.1) li.le)
  exact stop _ _ ti v.1 ei.symm ni li.le ((z.cover _ _ v.1 ti ei).resolve_left bad)

def Hub (N : ℕ) (E : Finset (Finset V)) (v : V) : Prop :=
  Rich N E v ∧ ∃ C ⊆ H N E, (∀ u ∈ C, Has E C u 2) ∧ v ∈ C ∧ Has E C v (N-4)

def Pair (N : ℕ) (E : Finset (Finset V)) : Prop :=
  ∃ x y, Hub N E x ∧ Hub N E y ∧ OAdj E x y

theorem Has.mono {v : V} {n} (a : Has E S v n) (i : S ⊆ T) : Has E T v n := by
  obtain ⟨R,r,h,t⟩ := a
  exact ⟨R,r.trans i,h,t⟩

theorem pair_clique (h : Limit N E) (m : ¬ Ladder.Small N E) : Pair N E := by
  unfold Ladder.Small at m
  push Not at m
  obtain ⟨Q,k,r,n⟩ := m
  have le := h.size
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < Q.card by omega)
  have old v (i : v ∈ Q) u (j : u ∈ Q.erase v) : OAdj E v u :=
    ⟨(mem_erase.mp j).1.symm,k v i u (mem_erase.mp j).2 (mem_erase.mp j).1.symm⟩
  have rich v (i : v ∈ Q) : Hub N E v := by
    exact ⟨⟨r v i,Q.erase v,by rw [card_erase_of_mem i]; omega,
      fun _ a => ⟨r _ (mem_erase.mp a).2,old _ i _ a⟩⟩,Q,
      fun _ a => (mem_H h).mpr (r _ a),
      fun u q => ⟨Q.erase u,erase_subset ..,by rw [card_erase_of_mem q]; omega,old _ q⟩,
      i,Q.erase v,erase_subset ..,by rw [card_erase_of_mem i]; omega,old _ i⟩
  exact ⟨x,y,rich _ hx,rich _ hy,ne,k _ hx _ hy ne⟩

theorem pair (h : Limit N E) (size : 6 ≤ N) (b : ¬ Big N E) : Pair N E := by
  classical
  induction N generalizing E with
  | zero => omega
  | succ n ih =>
    by_cases sm : Ladder.Small (n+1) E
    case neg => exact pair_clique h sm
    let f := fun v => if Hub (n+1) E v then 1 else 0
    obtain ⟨C,p,s,best⟩ := peel E (H (n+1) E) f
    have five : 5 ≤ n := by omega
    obtain ⟨F,X,l,nb,z⟩ := descent ⟨h,sm⟩ five b (weight p)
    have lift (x) (r : Rich n F x) (cx : x ∈ C) (hit : ∃ w ∈ X, OAdj E x w)
        (low : 6 ≤ n → Hub n F x) : Pair (n+1) E := by
      obtain ⟨w,m,a⟩ := hit
      have le := z.order r.1 m a
      have cw := s.above _ cx _ ((mem_H h).mpr (z.extra _ m)) le
      have good : Hub (n+1) E x := by
        refine ⟨z.rich r m a,C,s.sub,s.two,cx,?_⟩
        by_cases e : 6 ≤ n
        · obtain ⟨_,T,t,g,_,R,u,k,j⟩ := low e
          have top v i := (mem_H l).mp (t (show v ∈ T from i))
          have sub := s.lift h z top g
          have no : w ∉ R := fun o => z.away _ (top _ (u o)) m
          refine ⟨insert w R,insert_subset cw (u.trans sub),by rw [card_insert_of_notMem no]; omega,?_⟩
          intro v hv
          rcases mem_insert.mp hv with rfl | i
          · exact a
          exact (z.exactAdj _ _ r.1 (top _ (u i))).mp (j _ i)
        have eq : n+1-4 = 2 := by omega
        rw [eq]
        exact s.two _ cx
      refine ⟨x,w,good,?_,a⟩
      by_contra no
      have := best _ cx _ cw le
      simp [f,good,no] at this
    obtain ⟨x,y,u,v,a,g,j⟩ : ∃ x y, Rich n F x ∧ Rich n F y ∧ OAdj F x y ∧
        (6 ≤ n → Hub n F x) ∧ (6 ≤ n → Hub n F y) := by
      by_cases d : 6 ≤ n
      · obtain ⟨x,y,u,v,a⟩ := ih l d nb
        exact ⟨x,y,u.1,v.1,a,fun _ => u,fun _ => v⟩
      obtain ⟨x,y,u,v,a⟩ := contact l nb
      exact ⟨x,y,u,v,a,fun q => (d q).elim,fun q => (d q).elim⟩
    rcases z.cover _ _ u.1 v.1 a with i | i
    · exact lift _ u (s.endpoints h five z u v a) i g
    exact lift _ v (s.endpoints h five z v u a.symm) i j

open BK9 BK9.K6Free V5.B.Layers

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V}

noncomputable def peaks (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (N : ℕ) :=
  (removable G L N).filter fun v => degIn G L v = N+1

theorem projection (a : Project G L N) (n : 5 ≤ N) :
    Limit N (edgeFam G L) ∧ ¬ Big N (edgeFam G L) ∧ H N (edgeFam G L) = peaks G L N := by
  classical
  have rem {v} : Rem (edgeFam G L) N v ↔ v ∈ removable G L N := by
    rw [Rem,del_edgeFam,hcol_edgeFam_iff (by omega),mem_removable]
    exact ⟨fun k => ⟨by_contra (fun j => a.bad (by rwa [erase_eq_of_notMem j] at k)),k⟩,And.right⟩
  have b : Limit N (edgeFam G L) := by
    obtain ⟨v,hv⟩ := a.hole
    refine ⟨n,wf_edgeFam _,fun e => a.bad (colOn_of_hcol_edgeFam e),⟨v,rem.mpr hv⟩,?_⟩
    intro u r
    rw [hdeg_edgeFam (mem_removable.mp (rem.mp r)).1]
    exact a.cap _ (rem.mp r)
  refine ⟨b,?_,?_⟩
  · rintro ⟨K,c,k⟩
    apply a.free K _ ⟨fun _ f _ g ne => (pair_mem_edgeFam.mp (k _ f _ g ne)).2.2,c⟩
    intro v hv
    obtain ⟨u,hu,uv⟩ := exists_mem_ne (show 1 < K.card by omega) v
    exact (pair_mem_edgeFam.mp (k v hv u hu uv.symm)).1
  ext v
  rw [mem_H b,Ladder.Top,rem,peaks,mem_filter]
  by_cases i : v ∈ removable G L N
  · rw [hdeg_edgeFam (mem_removable.mp i).1]
  simp [i]

theorem Has.bound {v d} (r : Has (edgeFam G L) S v d) : d ≤ degIn G S v := by
  obtain ⟨R,u,n,e⟩ := r
  exact n.trans (card_le_card (show R ⊆ anchors G S v from fun _ i =>
    mem_anchors.mpr ⟨u i,(oadj_edgeFam_iff.mp (e _ i)).2.2⟩))

def Cluster (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) (n : ℕ) : Prop :=
  C ⊆ S ∧ (∀ v ∈ C, 2 ≤ degIn G C v) ∧
    ∃ x ∈ C, ∃ y ∈ C, G.Adj x y ∧
      n ≤ degIn G C x + 4 ∧ n ≤ degIn G C y + 4 ∧
      n ≤ degIn G S x + 3 ∧ n ≤ degIn G S y + 3

theorem cluster (a : Project G L N) (n : 6 ≤ N) :
    ∃ C, Cluster G (peaks G L N) C N := by
  obtain ⟨h,b,eq⟩ := projection a (by omega)
  obtain ⟨x,y,⟨rx,A,u,p,xa,da⟩,⟨ry,B,v,q,yb,db⟩,xy⟩ := pair h n b
  have full (t) (i : Rich N (edgeFam G L) t) : N ≤ degIn G (H N (edgeFam G L)) t + 3 := by
    obtain ⟨_,R,k,e⟩ := i
    have hit : Has (edgeFam G L) (H N (edgeFam G L)) t R.card :=
      ⟨R,fun _ m => (mem_H h).mpr (e _ m).1,le_rfl,fun _ m => (e _ m).2⟩
    exact k.trans (Nat.add_le_add_right hit.bound _)
  rw [← eq]
  refine ⟨A ∪ B,union_subset u v,?_,x,mem_union_left _ xa,y,mem_union_right _ yb,
    (oadj_edgeFam_iff.mp xy).2.2,?_,?_,full _ rx,full _ ry⟩
  · intro t i
    rcases mem_union.mp i with m|m
    · exact ((p _ m).mono subset_union_left).bound
    exact ((q _ m).mono subset_union_right).bound
  · have d := (da.mono (subset_union_left (s₂ := B))).bound
    omega
  have d := (db.mono (subset_union_right (s₁ := A))).bound
  omega

theorem six (a : Project G L 6) : ∃ C, Cluster G (dense G L) C 6 := cluster a le_rfl

end V5.B.Rings

end

/-! ## Exchange.B.Budget -/

section
namespace V5.B.Budget

open BK9 BK9.K6Free BK9.Reverse BK9.GallaiForest Finset V5.B.Layers

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q L A B T : Finset V} {a b x y : V}

omit [DecidableEq V] in
theorem regular_count (k : ℕ) (h : ∀ v ∈ B, degIn G B v = k) :
    e2 G B = B.card * k := by
  unfold e2
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem even (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    ∃ n, e2 G B = 2*n := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0,by simp [e2]⟩
  | @insert v B hv ih =>
    obtain ⟨n,k⟩ := ih
    exact ⟨n+degIn G B v,by rw [e2_insert hv,k,mul_add]⟩

def trim (D B : Finset V) (b : V) := D \ B.erase b

omit [DecidableRel G.Adj] in
theorem rest (t : EndBlock G D B b) : b ∈ trim D B b :=
  mem_sdiff.mpr ⟨t.subset t.mem,notMem_erase _ _⟩

theorem trim_sub (D B : Finset V) (b : V) : trim D B b ⊆ D := sdiff_subset

theorem trim_edges (t : EndBlock G D B b) :
    e2 G D = e2 G B + e2 G (trim D B b) := by
  have eq : arcs G D = arcs G B ∪ arcs G (trim D B b) := by
    ext ⟨v,w⟩
    simp only [mem_union,mem_arcs]
    constructor
    · rintro ⟨vd,wd,e⟩
      by_cases i : v ∈ B.erase b
      · obtain ⟨n,h⟩ := mem_erase.mp i
        exact .inl ⟨h,t.closed _ h n _ wd e,e⟩
      by_cases j : w ∈ B.erase b
      · obtain ⟨n,h⟩ := mem_erase.mp j
        exact .inl ⟨t.closed _ h n _ vd e.symm,h,e⟩
      exact .inr ⟨mem_sdiff.mpr ⟨vd,i⟩,mem_sdiff.mpr ⟨wd,j⟩,e⟩
    rintro (⟨u,v,e⟩|⟨u,v,e⟩)
    · exact ⟨t.subset u,t.subset v,e⟩
    exact ⟨(mem_sdiff.mp u).1,(mem_sdiff.mp v).1,e⟩
  have one (v) (i : v ∈ B) (j : v ∈ trim D B b) : v = b :=
    by_contra fun n => (mem_sdiff.mp j).2 (mem_erase.mpr ⟨n,i⟩)
  rw [← arcs_card,← arcs_card,← arcs_card,eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨i,j,e⟩ := mem_arcs.mp hp
  obtain ⟨u,v,_⟩ := mem_arcs.mp hq
  exact e.ne ((one _ i u).trans (one _ j v).symm)

omit [DecidableRel G.Adj] in
theorem trim_size (t : EndBlock G D B b) :
    (trim D B b).card + B.card = D.card + 1 := by
  rw [trim,card_sdiff_of_subset ((erase_subset ..).trans t.subset),card_erase_of_mem t.mem]
  have := card_le_card t.subset
  have := t.two_le
  omega

omit [DecidableRel G.Adj] in
theorem trim_conn (c : ConnOn G D) (t : EndBlock G D B b) : ConnOn G (trim D B b) := by
  apply connOn_of_root (rest t)
  intro v hv
  have h := c b (t.subset t.mem) v (mem_sdiff.mp hv).1
  induction h with
  | refl => exact .refl
  | @tail u v _ a ih =>
    by_cases i : u ∈ B.erase b
    · have m := t.closed _ (mem_erase.mp i).2 (mem_erase.mp i).1 _ a.2 a.1
      have e : v = b := by_contra fun n => (mem_sdiff.mp hv).2 (mem_erase.mpr ⟨n,m⟩)
      rw [e]
    exact (ih (mem_sdiff.mpr ⟨Reach.mem (by assumption) (t.subset t.mem),i⟩)).tail ⟨a.1,hv⟩

def Free (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∀ B ⊆ L, CliqueOn G B → B.card ≤ 6

theorem cost (t : EndBlock G D B b) (g : GallaiOn G D) (f : Free G D) :
    ∃ k, e2 G B + k = 6 * (B.card - 1) ∧ (k = 0 ∨ k ≥ 4) := by
  rcases t.clique_or_oddCycle g with k|z
  · have u := f _ t.subset k
    have v := t.two_le
    rw [regular_count (B.card-1) (fun _ i => by have := k.degIn_add_one i; omega)]
    generalize B.card = n at *
    interval_cases n <;> first | exact ⟨4,by decide⟩ | exact ⟨6,by decide⟩ | exact ⟨0,by decide⟩
  rw [regular_count 2 z.2.2.2]
  have := z.2.1
  exact ⟨4 * B.card - 6,by omega,.inr (by omega)⟩

theorem gap (c : ConnOn G D) (g : GallaiOn G D) (f : Free G D) (d : D.Nonempty) :
    e2 G D + 6 = 6 * D.card ∨ e2 G D + 10 ≤ 6 * D.card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    obtain ⟨u,m⟩ := d
    by_cases n : 2 ≤ D.card
    · obtain ⟨B,b,t,_⟩ := exists_endBlock c n m
      have k := trim_size t
      have two := t.two_le
      have s := trim_sub D B b
      have i := ih _ (ssubset_iff_of_subset s |>.mpr (by
        obtain ⟨v,hv,vb⟩ := exists_mem_ne (show 1 < B.card by omega) b
        exact ⟨v,t.subset hv,fun h => (mem_sdiff.mp h).2 (mem_erase.mpr ⟨vb,hv⟩)⟩))
        (trim_conn c t) (fun _ p => g _ (p.trans s)) (fun _ p => f _ (p.trans s)) ⟨b,rest t⟩
      obtain ⟨l,r,z⟩ := cost t g f
      rw [trim_edges t]
      omega
    have e : D = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by rw [card_singleton]; omega)).symm
    left
    rw [e,regular_count 0 (by simp [degIn,anchors]),card_singleton]

structure Case (G : SimpleGraph V) [DecidableRel G.Adj] (L Q D : Finset V) : Prop where
  crit : Crit G 6 L
  sub : Q ⊆ L
  eq : D = L \ Q
  clique : CliqueOn G Q
  size : Q.card = 4 ∨ Q.card = 6
  free : Free G L
  high : ∀ x ∈ Q, degIn G L x = 7
  low : ∀ x ∈ D, degIn G L x = 6

theorem Case.ds (s : Case G L Q D) : D ⊆ L := s.eq ▸ sdiff_subset

theorem Case.gallai (s : Case G L Q D) : GallaiOn G D :=
  fun B u => lowGallai G 6 L s.crit B fun _ i => mem_filter.mpr ⟨s.ds (u i),s.low _ (u i)⟩

theorem Case.conn (s : Case G L Q D) : ConnOn G D := by
  rw [s.eq]
  exact Moon.crit_conn_off s.crit s.clique

theorem Case.sum (s : Case G L Q D) (x : V) :
    degIn G D x + degIn G Q x = degIn G L x := by
  rw [s.eq,← degIn_union sdiff_disjoint,sdiff_union_of_subset s.sub]

theorem Case.capacity (s : Case G L Q D) (i : x ∈ Q) :
    degIn G D x + Q.card = 8 := by
  have := s.sum x
  have := s.high _ i
  have := s.clique.degIn_add_one i
  omega

omit [DecidableEq V] in
theorem cross (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, degIn G B x = ∑ x ∈ B, degIn G A x := by
  unfold degIn anchors
  simp only [card_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

theorem Case.count (s : Case G L Q D) :
    e2 G D + Q.card * (8-Q.card) = 6 * D.card := by
  have h : (∑ x ∈ D, degIn G Q x) = Q.card * (8-Q.card) := by
    rw [cross,sum_congr rfl (show ∀ x ∈ Q, degIn G D x = 8-Q.card from
        fun x i => by have := s.capacity i; omega),sum_const,nsmul_eq_mul,Nat.cast_id]
  unfold e2
  rw [← h,← sum_add_distrib,sum_congr rfl (show ∀ x ∈ D, degIn G D x + degIn G Q x = 6 from
    fun x i => (s.sum x).trans (s.low x i)),sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem Case.shared (s : Case G L Q D) (u : B ⊆ D) (c : TwoConnOn G B) (e : A ⊆ B)
    (ne : A.Nonempty) (closed : ∀ v ∈ A, ∀ w ∈ D, G.Adj v w → w ∈ B) :
    ∃ T ⊆ Q, ∀ v ∈ A, anchors G Q v = T := by
  obtain ⟨x,hx⟩ := ne
  have l := u.trans s.ds
  obtain ⟨f,bnd,proper⟩ := (s.crit.2 x (l (e hx))).mono (show L \ B ⊆ L.erase x by
    intro v hv
    exact mem_erase.mpr ⟨fun p => (mem_sdiff.mp hv).2 (p.symm ▸ e hx),(mem_sdiff.mp hv).1⟩)
  let P := fun _ : V => range 6
  have fail : ¬ ListCol G B (left G L B P f) := by
    intro h
    obtain ⟨z,sz,pr⟩ := glue (L := P) (fun a i => mem_range.mpr (bnd a i)) proper h
    exact s.crit.1 ⟨z,fun v i => mem_range.mp (sz v i),pr⟩
  obtain ⟨F,uniform⟩ := lists_equal c ⟨x,e hx⟩
    (L := left G L B P f) (fun z hz => card_left l f (by
      rw [s.low z (u hz)]; simp [P])) fail
  have sub : Q ⊆ L \ B := by
    intro v i
    exact mem_sdiff.mpr ⟨s.sub i,fun j => (mem_sdiff.mp (show v ∈ L \ Q by rw [← s.eq]; exact u j)).2 i⟩
  have iff (v) (i : v ∈ A) (w) (j : w ∈ Q) : G.Adj v w ↔ f w ∉ F := by
    rw [← (uniform _ (e i)).1]
    constructor
    · exact fun a k => (mem_sdiff.mp k).2 (mem_image_of_mem _ (mem_anchors.mpr ⟨sub j,a⟩))
    intro no
    obtain ⟨z,m,r⟩ := mem_image.mp (show f w ∈ (anchors G (L \ B) v).image f from
      by_contra fun k => no (mem_sdiff.mpr ⟨mem_range.mpr (bnd _ (sub j)),k⟩))
    obtain ⟨zl,a⟩ := mem_anchors.mp m
    have zq : z ∈ Q := by
      by_contra k
      exact (mem_sdiff.mp zl).2 (closed _ i _ (by rw [s.eq]; exact mem_sdiff.mpr ⟨(mem_sdiff.mp zl).1,k⟩) a)
    have eq : z = w := by_contra fun n => proper _ zl _ (sub j) (s.clique _ zq _ j n) r
    exact eq ▸ a
  refine ⟨anchors G Q x,filter_subset ..,?_⟩
  intro v i
  ext w
  rw [mem_anchors,mem_anchors]
  exact and_congr_right fun j => (iff v i w j).trans (iff x hx w j).symm

theorem Case.not_two (s : Case G L Q D) : ¬ TwoConnOn G D := by
  intro c
  have eq := s.count
  have n := s.size
  have pos : D.Nonempty := card_pos.mp (by rcases n with n|n <;> rw [n] at eq <;> omega)
  obtain ⟨T,u,f⟩ := s.shared Subset.rfl c Subset.rfl pos (fun _ _ _ i _ => i)
  obtain ⟨x,i⟩ := pos
  have tt : T.Nonempty := by
    by_contra z
    have zero : ∀ v ∈ D, degIn G D v = 6 := by
      intro v hv
      have d := s.sum v
      rw [s.low _ hv,show degIn G Q v = (anchors G Q v).card from rfl,f v hv,not_nonempty_iff_eq_empty.mp z,card_empty,add_zero] at d
      exact d
    rw [regular_count 6 zero] at eq
    rcases n with n|n <;> rw [n] at eq <;> omega
  obtain ⟨y,j⟩ := tt
  have cap := s.capacity (u j)
  have full : anchors G D y = D := by
    exact Subset.antisymm (filter_subset ..) (fun _ m => mem_anchors.mpr ⟨m,
      (mem_anchors.mp (show y ∈ anchors G Q _ by rw [f _ m]; exact j)).2.symm⟩)
  rw [degIn,full] at cap
  have q : T = Q := by
    refine Subset.antisymm u ?_
    intro v hv
    have d := s.capacity hv
    obtain ⟨w,k⟩ := card_pos.mp (show 0 < (anchors G D v).card by
      change 0 < degIn G D v
      omega)
    obtain ⟨l,a⟩ := mem_anchors.mp k
    rw [← f _ l]
    exact mem_anchors.mpr ⟨hv,a.symm⟩
  have deg v (m : v ∈ D) : degIn G D v + Q.card = 6 := by
    have d := s.sum v
    rwa [show degIn G Q v = (anchors G Q v).card from rfl,f _ m,q,s.low _ m] at d
  rcases s.gallai _ Subset.rfl c with cl|cy
  · have := cl.degIn_add_one i
    have := deg x i
    omega
  obtain ⟨p,pn⟩ := cy.1
  omega

theorem Case.end_info (s : Case G L Q D) (t : EndBlock G D B b) :
    ∃ T ⊆ Q, (∀ v ∈ B.erase b, ∀ w ∈ T, G.Adj v w) ∧
      ∃ k, e2 G B + k = 6 * (B.card - 1) ∧ 4 ≤ k ∧
        (Q.card = 4 → k ≤ 6 → (k = 4 ∧ T.card = 2 ∧ (B.erase b).card = 4) ∨
          (k = 6 ∧ 3 ≤ T.card ∧ 2 ≤ (B.erase b).card)) := by
  obtain ⟨x,i,ne⟩ := exists_mem_ne (show 1 < B.card from t.two_le) b
  have xb := mem_erase.mpr ⟨ne,i⟩
  obtain ⟨T,u,f⟩ := s.shared t.subset t.twoConn (erase_subset b B) ⟨x,xb⟩
    (fun _ r => t.closed _ (mem_erase.mp r).2 (mem_erase.mp r).1)
  have all (v) (r : v ∈ B.erase b) (w) (j : w ∈ T) : G.Adj v w :=
    (mem_anchors.mp (show w ∈ anchors G Q v by rwa [f v r])).2
  refine ⟨T,u,all,?_⟩
  have d := s.sum x
  rw [s.low _ (t.subset i),t.degIn_eq i ne,show degIn G Q x = (anchors G Q x).card from rfl,f _ xb] at d
  have sz := s.size
  have l := card_le_card u
  have r := t.two_le
  have cap (z : 0 < T.card) : B.card + Q.card ≤ 9 := by
    obtain ⟨y,j⟩ := card_pos.mp z
    have e := (card_le_card (show B.erase b ⊆ anchors G D y from fun v h =>
      mem_anchors.mpr ⟨t.subset (mem_erase.mp h).2,(all _ h _ j).symm⟩))
    rw [card_erase_of_mem t.mem] at e
    have := s.capacity (u j)
    unfold degIn at this
    omega
  rcases t.clique_or_oddCycle s.gallai with cl|cy
  · have hi := s.free _ (t.subset.trans s.ds) cl
    have := cl.degIn_add_one i
    have := cap (by omega)
    rw [regular_count (B.card - 1) (fun _ j => by have := cl.degIn_add_one j; omega),
      card_erase_of_mem t.mem]
    have lt : B.card ≤ 5 := by omega
    generalize B.card = n at *
    interval_cases n <;> first | exact ⟨4,by omega⟩ | exact ⟨6,by omega⟩
  have := cy.2.1
  rw [cy.2.2.2 x i] at d
  rw [regular_count 2 cy.2.2.2,card_erase_of_mem t.mem]
  exact ⟨4 * B.card - 6,by omega,by omega,by omega⟩

theorem Case.impossible (s : Case G L Q D) : False := by
  obtain ⟨A,a,B,b,p,q,j⟩ := exists_two_endBlocks s.conn s.not_two
  have d : Disjoint (A.erase a) (B.erase b) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (j x (mem_erase.mp hx).2 (mem_erase.mp hx).1 x
      (mem_erase.mp hy).2 (mem_erase.mp hy).1).1 rfl
  have qb : B ⊆ trim D A a := by
    intro x hx
    refine mem_sdiff.mpr ⟨q.subset hx,fun i => ?_⟩
    have eq : x = b := by_contra fun n => disjoint_left.mp d i (mem_erase.mpr ⟨n,hx⟩)
    subst x
    have nb : 0 < degIn G B b := by
      rcases q.clique_or_oddCycle s.gallai with cl|cy
      · have := cl.degIn_add_one q.mem
        have := q.two_le
        omega
      rw [cy.2.2.2 b q.mem]; decide
    obtain ⟨v,hv,ev⟩ := degIn_pos_iff.mp nb
    exact (j b (mem_erase.mp i).2 (mem_erase.mp i).1 v hv ev.ne.symm).2 ev
  have q' : EndBlock G (trim D A a) B b :=
    ⟨qb,q.two_le,q.twoConn,q.mem,fun _ i n _ m => q.closed _ i n _ (mem_sdiff.mp m).1⟩
  have sub := (trim_sub _ B b).trans (trim_sub D A a)
  have g := gap (trim_conn (trim_conn s.conn p) q')
    (fun _ i => s.gallai _ (i.trans sub)) (fun _ i => s.free _ (i.trans (sub.trans s.ds)))
    ⟨b,rest q'⟩
  obtain ⟨T,u,f,k,t,l,r⟩ := s.end_info p
  obtain ⟨U,v,e,h,w,m,y⟩ := s.end_info q
  have na := trim_size p
  have nb := trim_size q'
  have nn := s.count
  have pa := p.two_le
  have pb := q.two_le
  rw [trim_edges p,trim_edges q'] at nn
  rcases s.size with n|n
  · rw [n] at nn
    have ty := r n (by omega)
    have uy := y n (by omega)
    have ss := (card_le_card (union_subset u v)).trans_eq n
    have := card_union_add_card_inter T U
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
    obtain ⟨zt,zu⟩ := mem_inter.mp hz
    have cap := s.capacity (u zt)
    have i : A.erase a ∪ B.erase b ⊆ anchors G D z :=
      union_subset (fun _ i => mem_anchors.mpr
        ⟨p.subset (mem_erase.mp i).2,(f _ i _ zt).symm⟩)
        (fun _ i => mem_anchors.mpr ⟨q.subset (mem_erase.mp i).2,(e _ i _ zu).symm⟩)
    have lt := card_le_card i
    rw [card_union_of_disjoint d] at lt
    unfold degIn at cap
    omega
  rw [n] at nn
  omega

theorem off_clique (c : Crit G 6 L) (cap : ∀ x ∈ L, degIn G L x ≤ 7)
    (free : ∀ B ⊆ L, ¬ G.IsNClique 7 B) : ¬ CliqueOn G (dense G L) := by
  intro cl
  let Q := dense G L
  let D := L \ Q
  have sub : Q ⊆ L := fun _ i => (mem_removable.mp (mem_filter.mp i).1).1
  have high : ∀ x ∈ Q, degIn G L x = 7 := fun _ i => (mem_filter.mp i).2
  have low (x) (i : x ∈ D) : degIn G L x = 6 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp i
    have ne : degIn G L x ≠ 7 := fun m =>
      b (mem_filter.mpr ⟨mem_removable.mpr ⟨a,c.2 _ a⟩,m⟩)
    have := c.le_degIn a
    have := cap _ a
    omega
  have f : Free G L := by
    intro B i k
    by_contra! n
    obtain ⟨A,u,t⟩ := exists_subset_card_eq (show 7 ≤ B.card by omega)
    exact free A (u.trans i) ⟨fun _ a _ b ne => k _ (u a) _ (u b) ne,t⟩
  have n := f Q sub cl
  have eq : D ∪ Q = L := sdiff_union_of_subset sub
  have dj : Disjoint D Q := sdiff_disjoint
  obtain ⟨z,k⟩ := even G L
  unfold e2 at k
  rw [← eq] at k
  rw [sum_union dj] at k
  simp only [eq] at k
  rw [sum_congr rfl low,sum_congr (s₁ := Q) rfl high,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,Nat.cast_id,Nat.cast_id] at k
  have hole : (removable G L 6).Nonempty := by
    have ne : L.Nonempty := by
      by_contra h
      exact c.1 (colOn_of_card_le (by rw [not_nonempty_iff_eq_empty.mp h]; simp))
    obtain ⟨v,hv⟩ := ne
    exact ⟨v,mem_removable.mpr ⟨hv,c.2 v hv⟩⟩
  have proj : Project G L 6 :=
    ⟨c.1,hole,fun _ i => cap _ (mem_removable.mp i).1,free⟩
  obtain ⟨C,cs,_,x,hx,_,_,_,_,_,d,_⟩ := Rings.six proj
  have jj : anchors G Q x ⊆ Q.erase x :=
    fun _ h => mem_erase.mpr ⟨(mem_anchors.mp h).2.ne.symm,(mem_anchors.mp h).1⟩
  have le : degIn G Q x ≤ (Q.erase x).card := card_le_card jj
  rw [card_erase_of_mem (show x ∈ Q from cs hx)] at le
  change 6 ≤ degIn G Q x + 3 at d
  exact Case.impossible (D := D) (Q := Q) ⟨c,sub,rfl,cl,by omega,f,high,low⟩

theorem rigid (a : Project G D 6) (cl : CliqueOn G (dense G D)) :
    removable G D 6 = dense G D ∧ G.IsNClique 6 (dense G D) := by
  have same : removable G D 6 = dense G D := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro x h
    by_contra no
    obtain ⟨L,u,c⟩ := exists_crit _ a.bad
    have xl : x ∈ L := by
      by_contra n
      exact c.1 ((mem_removable.mp h).2.mono fun _ i =>
        mem_erase.mpr ⟨fun e => n (e ▸ i),u i⟩)
    have deg (v) (i : v ∈ D) (n : v ∉ dense G D) (col : ColOn G (D.erase v) 6) :
        degIn G D v ≤ 6 := by
      have r := mem_removable.mpr ⟨i,col⟩
      have := a.cap _ r
      have ne : degIn G D v ≠ 7 := fun e => n (mem_filter.mpr ⟨r,e⟩)
      omega
    have low := Moon.propagation c u cl (mem_sdiff.mpr ⟨xl,no⟩) (mem_removable.mp h).2 deg
    have cap (v) (i : v ∈ L) : degIn G L v ≤ 7 := by
      by_cases t : v ∈ dense G D
      · exact (degIn_mono u v).trans (a.cap _ (mem_filter.mp t).1)
      exact (low _ (mem_sdiff.mpr ⟨i,t⟩)).2.1.le.trans (by decide)
    have sub : dense G L ⊆ dense G D := by
      intro y j
      by_contra n
      have d := (low _ (mem_sdiff.mpr ⟨(mem_removable.mp (mem_filter.mp j).1).1,n⟩)).2.1
      have := (mem_filter.mp j).2
      omega
    exact off_clique c cap (fun _ q => a.free _ (q.trans u))
      (fun _ i _ j => cl _ (sub i) _ (sub j))
  refine ⟨same,fun _ i _ j => cl _ i _ j,?_⟩
  obtain ⟨x,r⟩ := a.hole
  have i := (show x ∈ dense G D from same ▸ r)
  have k := rem_neighbors a.bad r (mem_filter.mp i).2
  rw [same] at k
  have := cl.degIn_add_one i
  by_contra n
  obtain ⟨B,p,b⟩ := exists_subset_card_eq (show 7 ≤ (dense G D).card by omega)
  exact a.free B (fun _ j => (mem_removable.mp (mem_filter.mp (p j)).1).1)
    ⟨fun _ l _ t => cl _ (p l) _ (p t),b⟩

end V5.B.Budget

end
