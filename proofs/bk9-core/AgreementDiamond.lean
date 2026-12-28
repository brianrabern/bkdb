import AgreementTwins

/-! A common triangle cannot occur in a least counterexample. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T R : Finset V} {x y z : V}

namespace Common
variable (p : Common G S T x y) (h : Least G S) (cl : CliqueOn G T)
include p h cl

theorem different {c : V → ℕ} (hc : FourOn G (S \ T) c) (eq : c x = c y)
    {i} (m : i ∈ T) (a : anchors G (S \ T) i = {x,y,z}) : c z ≠ c x := by
  intro same
  have k := (p.tight h.crit h.frame (clique_two_conn cl).1 hc eq i m).2
  have l : #(range 4) - #((anchors G (S \ T) i).image c) ≤ #(residual G S T c i) :=
    le_card_sdiff ..
  rw [← k] at l
  simp [a,same,eq] at l
  have := cl.degIn_add_one m
  have := p.size
  omega

theorem outside {i} (m : i ∈ T) (mz : z ∈ off S T x y) (iz : G.Adj i z) :
    anchors G (S \ T) i = {x,y,z} := by
  have d := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
  rw [union_sdiff_of_subset p.sub,((p.triangle h cl).1 i m).2] at d
  have mx := mem_sdiff.mpr (And.intro p.sx p.out.1)
  have my := mem_sdiff.mpr (And.intro p.sy p.out.2)
  obtain ⟨ms,no⟩ := mem_sdiff.mp mz
  simp only [mem_insert,mem_singleton,not_or] at no
  symm
  apply eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨mx,(p.l i m).symm⟩)
    (insert_subset (mem_anchors.mpr ⟨my,(p.r i m).symm⟩)
    (singleton_subset_iff.mpr (mem_anchors.mpr ⟨ms,iz⟩))))
  rw [card_insert_of_notMem (by simp [p.ne,Ne.symm no.1]),card_pair (Ne.symm no.2)]
  change degIn G (S \ T) i ≤ 2 + 1
  have := cl.degIn_add_one m
  have := p.size
  omega

theorem noThird (mz : z ∈ off S T x y) (all : ∀ i ∈ T, G.Adj z i) : False := by
  obtain ⟨hi,dx,dy⟩ := p.triangle h cl
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < T.card by rw [p.size]; decide)
  obtain ⟨ms,no⟩ := mem_sdiff.mp mz
  obtain ⟨sz,oz⟩ := mem_sdiff.mp ms
  simp only [mem_insert,mem_singleton,not_or] at no
  have apart {v} (sv : v ∈ S) (ov : v ∉ T) (nv : z ≠ v)
      (l : ∀ j ∈ T, G.Adj v j) : ¬ G.Adj z v := by
    intro g
    apply h.crit.no_high_five (insert_subset sz (insert_subset sv p.sub))
      (by rw [card_insert_of_notMem (by simp [nv,oz]),card_insert_of_notMem ov,p.size]) _
      (mem_insert_of_mem (mem_insert_of_mem m)) (hi i m).2.ge
    exact extend_clique (extend_clique cl l) (by simpa using And.intro g all)
  have zx := apart p.sx p.out.1 no.1 p.l
  have zy := apart p.sy p.out.2 no.2 p.r
  have q : Common G S T z x := ⟨p.sub,p.size,sz,p.sx,no.1,zx,all,p.l⟩
  let A := (S \ T) \ {x,y,z}
  have sub : A ⊂ S := Finset.ssubset_of_subset_of_ssubset sdiff_subset
    (sdiff_ssubset p.sub ⟨i,m⟩)
  have small {v} (d : degIn G S v = 4) (l : ∀ j ∈ T, G.Adj v j) :
      #(anchors G A v) ≤ 1 := by
    have r := reserve sub.1 (show T ⊆ anchors G S v from
      fun j n => mem_anchors.mpr ⟨p.sub n,l j n⟩)
      (disjoint_sdiff.symm.mono_left sdiff_subset)
    rw [d,p.size] at r
    exact show degIn G A v ≤ 1 by omega
  have few : #(({x,y,z} : Finset V).biUnion (anchors G A)) ≤ 3 := by
    rw [biUnion_insert,biUnion_insert,singleton_biUnion]
    exact (card_union_le ..).trans (Nat.add_le_add (small dx p.l)
      ((card_union_le ..).trans (Nat.add_le_add (small dy p.r) (small (q.triangle h cl).2.1 all))))
  obtain ⟨c,b,v⟩ := h.crit.colour_proper sub
  have ind : ∀ u ∈ ({x,y,z} : Finset V), ∀ w ∈ ({x,y,z} : Finset V), ¬ G.Adj u w := by
    simp [p.miss,zx,zy,show ¬ G.Adj x z from fun e => zx e.symm,
      show ¬ G.Adj y z from fun e => zy e.symm,show ¬ G.Adj y x from fun e => p.miss e.symm]
  obtain ⟨d,hc,_,same⟩ := put (FourOn.mk b v) ind few
  exact p.different h cl hc (same x (by simp) y (by simp)) m
    (p.outside h cl m mz (all i m).symm) (same z (by simp) x (by simp))


theorem third (i) (m : i ∈ T) : ∃ z ∈ off S T x y, G.Adj i z := by
  have d := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
  rw [union_sdiff_of_subset p.sub,((p.triangle h cl).1 i m).2] at d
  have := cl.degIn_add_one m
  have := p.size
  obtain ⟨z,a,n⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair p.ne).trans_lt (show 2 < #(anchors G (S \ T) i) from
      show 2 < degIn G (S \ T) i by omega))
  exact ⟨z,mem_sdiff.mpr ⟨(mem_anchors.mp a).1,n⟩,(mem_anchors.mp a).2⟩

theorem low {i} (m : i ∈ T) (mz : z ∈ off S T x y) (e : G.Adj i z) :
    degIn G S z = 4 ∧ degIn G (off S T x y) z ≤ 3 := by
  have sz := p.away.1 mz
  have hi := (p.triangle h cl).1
  have l : degIn G S z = 4 := by
    by_contra bad
    have hz : HighAt G S z :=
      ⟨sz,by have := h.frame.cap z sz; have := h.crit.min_degree sz; omega⟩
    apply p.noThird h cl mz
    intro j n
    by_cases eq : j = i
    · exact eq.symm ▸ e.symm
    have zo := (mem_sdiff.mp (mem_sdiff.mp mz).1).2
    exact h.frame.cluster hz (hi j n) (hi i m) (fun g => zo (g ▸ n)) e.symm (cl j n i m eq)
  have k := reserve p.away.1 (singleton_subset_iff.mpr (mem_anchors.mpr ⟨p.sub m,e.symm⟩))
    (disjoint_sdiff.symm.mono_left sdiff_subset |>.mono_right (singleton_subset_iff.mpr m))
  rw [card_singleton,l] at k
  exact ⟨l,by omega⟩

theorem same {i j w} (m : i ∈ T) (n : j ∈ T) (mz : z ∈ off S T x y)
    (mw : w ∈ off S T x y) (e : G.Adj i z) (f : G.Adj j w)
    {c} (hc : FourOn G (off S T x y) c) : c z = c w := by
  obtain ⟨_,dx,dy⟩ := p.triangle h cl
  obtain ⟨d,v,eq,keep⟩ := p.extend (by omega) hc
  have cn := clique_two_conn cl
  obtain ⟨_,k⟩ := lists_equal cn ⟨i,m⟩
    (fun u a => (p.tight h.crit h.frame cn.1 v eq u a).2.le) (blocked h.crit v)
  rw [← keep z mz,← keep w mw]
  by_contra ne
  have a := p.outside h cl m mz e
  have b := p.outside h cl n mw f
  have diff := p.different h cl v eq m a
  have mem : d z ∈ residual G S T d j := mem_sdiff.mpr
    ⟨mem_range.mpr (v.bound z (mem_sdiff.mp mz).1),by simp [b,← eq,diff,ne]⟩
  rw [(k j n).1,← (k i m).1] at mem
  exact (mem_sdiff.mp mem).2 (mem_image.mpr ⟨z,by simp [a],rfl⟩)

end Common


namespace Least
variable [Finite V] (h : Least G S)
include h

theorem noDiamond (p : Common G S T x y) (cl : CliqueOn G T) : False := by
  classical
  let A := Common.off S T x y
  have ex (i : V) : ∃ u, i ∈ T → u ∈ A ∧ G.Adj i u := by
    by_cases m : i ∈ T
    · obtain ⟨u,a,b⟩ := p.third h cl i m
      exact ⟨u,fun _ => ⟨a,b⟩⟩
    exact ⟨x,fun n => (m n).elim⟩
  choose t k using ex
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < T.card by rw [p.size]; decide)
  obtain ⟨b,n,ne⟩ : ∃ b ∈ T, t a ≠ t b := by
    by_contra! no
    exact p.noThird h cl (k a m).1 (fun i l => by rw [no i l]; exact (k i l).2.symm)
  have pair {i j} (u : i ∈ T) (v : j ∈ T) (d : t i ≠ t j) :=
    h.twins p.away (p.low h cl u (k i u).1 (k i u).2).2
      (p.low h cl v (k j v).1 (k j v).2).2
      (show ForcedPair G A (t i) (t j) from
        ⟨(k i u).1,(k j v).1,d,fun _ hc =>
          p.same h cl u v (k i u).1 (k j v).1 (k i u).2 (k j v).2 hc⟩)
  obtain ⟨D,_,q,cd,eq,_⟩ := pair m n ne
  have inc : T.image t ⊆ {t a,t b} := by
    intro w l
    obtain ⟨i,u,rfl⟩ := mem_image.mp l
    by_contra miss
    obtain ⟨E,_,r,_,ee,_⟩ := pair m u (fun g => miss (by simp [g]))
    have de : D = E := eq.symm.trans ee
    apply q.noThird h cd (mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨p.away.1 (k i u).1,de.symm ▸ r.out.2⟩,miss⟩)
    exact fun j l => r.r j (de ▸ l)
  have inj : Set.InjOn t ↑T := by
    intro i u j v g
    change i ∈ T at u
    change j ∈ T at v
    have deg : degIn G A (t i) = 3 := by
      by_cases d : t a = t i
      · rw [← d]; exact (congrArg Finset.card eq).trans q.size
      obtain ⟨E,_,r,_,_,e⟩ := pair m u d
      exact (congrArg Finset.card e).trans r.size
    by_contra ij
    have l := reserve p.away.1 (insert_subset (mem_anchors.mpr ⟨p.sub u,(k i u).2.symm⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨p.sub v,show G.Adj (t i) j by
        rw [g]; exact (k j v).2.symm⟩)))
      ((disjoint_sdiff.symm.mono_left sdiff_subset).mono_right
        (insert_subset u (singleton_subset_iff.mpr v)))
    rw [card_pair ij,(p.low h cl u (k i u).1 (k i u).2).1,deg] at l
    omega
  have lt := card_le_card inc
  rw [card_image_of_injOn inj,p.size,card_pair ne] at lt
  omega

/-- Both vertices can have either original degree. -/
theorem flexible (sub : R ⊂ S) (xm : x ∈ R) (ym : y ∈ R) (ne : x ≠ y)
    (dx : degIn G R x ≤ 3) (dy : degIn G R y ≤ 3) :
    ∃ c, FourOn G R c ∧ c x ≠ c y := by
  by_contra! no
  obtain ⟨_,_,p,cl,_⟩ := h.twins sub dx dy ⟨xm,ym,ne,no⟩
  exact h.noDiamond p cl

end Least
end BK9.V3.Agreement
