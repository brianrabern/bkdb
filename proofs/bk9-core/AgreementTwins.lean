import AgreementCommon

/-! The two ends need only have degree at most three on the colored shore.
Their original degrees are unrestricted within the frame. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj] {S R X : Finset V} {x y : V}

structure Join (G H : SimpleGraph V) (R X : Finset V) (x y : V) : Prop where
  sub : X ⊆ R
  xm : x ∈ X
  ym : y ∈ X
  back : ∀ {a b}, a ∈ X → b ∈ X → H.Adj a b →
    G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

namespace Join
variable (j : Join G H R X x y)
include j
omit [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem swap : Join G H R X y x :=
  ⟨j.sub,j.ym,j.xm,fun a b e => (j.back a b e).imp_right Or.symm⟩

theorem bound (dx : degIn G R x ≤ 3) : degIn H X x ≤ 4 := by
  have a : anchors H X x ⊆ insert y (anchors G R x) := by
    intro w hw
    obtain ⟨m,e⟩ := mem_anchors.mp hw
    rcases j.back j.xm m e with g|⟨_,rfl⟩|⟨_,rfl⟩
    · exact mem_insert_of_mem (mem_anchors.mpr ⟨j.sub m,g⟩)
    · simp
    · exact (e.ne rfl).elim
  exact (card_le_card a).trans ((card_insert_le ..).trans (Nat.add_le_add_right dx 1))

variable (h : Least G S) (sub : R ⊂ S) (dx : degIn G R x ≤ 3) (dy : degIn G R y ≤ 3)
include sub h dx dy
theorem lift {i} (hi : HighAt H X i) :
    HighAt G S i ∧ anchors H X i = anchors G S i := by
  have k := hi.2
  have a : i ≠ x := by rintro rfl; have := j.bound dx; omega
  have b : i ≠ y := by rintro rfl; have := j.swap.bound dy; omega
  have m := sub.1 (j.sub hi.1)
  have inc : anchors H X i ⊆ anchors G S i := by
    intro w l
    obtain ⟨n,e⟩ := mem_anchors.mp l
    exact mem_anchors.mpr ⟨sub.1 (j.sub n),(j.back hi.1 n e).resolve_right (by tauto)⟩
  have eq := eq_of_subset_of_card_le inc ((h.frame.cap _ m).trans k.ge)
  exact ⟨⟨m,by unfold degIn; rw [← eq]; exact k⟩,eq⟩

theorem frame : Frame H X := by
  have inc {i k} (hi : HighAt H X i) (km : k ∈ X) : H.Adj i k ↔ G.Adj i k := by
    have a := (j.lift h sub dx dy hi).2
    exact ⟨fun e => (mem_anchors.mp (a ▸ (mem_anchors.mpr ⟨km,e⟩ : k ∈ anchors H X i) :
      k ∈ anchors G S i)).2,fun e => (mem_anchors.mp (a.symm ▸
        (mem_anchors.mpr ⟨sub.1 (j.sub km),e⟩ : k ∈ anchors G S i) : k ∈ anchors H X i)).2⟩
  have high {i} (m : HighAt H X i) := (j.lift h sub dx dy m).1
  constructor
  · intro i m
    by_cases a : i = x
    · subst i; exact (j.bound dx).trans (by decide)
    by_cases b : i = y
    · subst i; exact (j.swap.bound dy).trans (by decide)
    have old : anchors H X i ⊆ anchors G S i := by
      intro w l
      obtain ⟨n,e⟩ := mem_anchors.mp l
      exact mem_anchors.mpr ⟨sub.1 (j.sub n),(j.back m n e).resolve_right (by tauto)⟩
    exact (card_le_card old).trans (h.frame.cap i (sub.1 (j.sub m)))
  · intro i k u hi hk hu ne l r
    exact (inc hi hk.1).mpr (h.frame.cluster (high hi) (high hk) (high hu) ne
      ((inc hi hu.1).mp l) ((inc hk hu.1).mp r))
  intro Q hi sz cl z zm zo a am b bm l r
  exact h.frame.single (fun i m => high (hi i m)) sz
    (fun _ i _ k ne => (inc (hi _ i) (hi _ k).1).mp (cl _ i _ k ne)) z
    (sub.1 (j.sub zm)) zo a am b bm ((inc (hi _ am) zm).mp l.symm).symm
    ((inc (hi _ bm) zm).mp r.symm).symm

theorem triangle (ch : CriticalOn H X) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    ∃ D ⊆ R, Common G S D x y ∧ CliqueOn G D := by
  have f := j.frame h sub dx dy
  have s := j.sub.trans sub.1
  have ore := h.ih H X ((card_le_card j.sub).trans_lt (card_lt_card sub)) ch f
  rcases ore.has_terminal f.cap f.covered with ⟨sz,cl⟩|⟨T,a,b,t,u,v⟩
  · let D := (X.erase x).erase y
    have m {i} (p : i ∈ D) : i ∈ X ∧ i ≠ x ∧ i ≠ y :=
      ⟨(mem_erase.mp (mem_erase.mp p).2).2,(mem_erase.mp (mem_erase.mp p).2).1,(mem_erase.mp p).1⟩
    have edge {i k} (p : i ∈ D) (n : k ∈ X) (d : i ≠ k) : G.Adj i k :=
      (j.back (m p).1 n (cl _ (m p).1 _ n d)).resolve_right (by have := m p; tauto)
    exact ⟨D,fun _ p => j.sub (m p).1,
      ⟨fun _ p => s (m p).1,by unfold D; rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,j.ym⟩),
        card_erase_of_mem j.xm,sz],s j.xm,s j.ym,ne,no,
        fun _ p => (edge p j.xm (m p).2.1).symm,fun _ p => (edge p j.ym (m p).2.2).symm⟩,
      fun _ p _ q d => edge p (m q).1 d⟩
  have ha : HighAt H X a := ⟨t.hx,u⟩
  have hb : HighAt H X b := ⟨t.hy,v⟩
  obtain ⟨ga,ea⟩ := j.lift h sub dx dy ha
  obtain ⟨gb,eb⟩ := j.lift h sub dx dy hb
  have tm {i} (m : i ∈ T) := (mem_filter.mp (t.low m)).1
  have l {i} (m : i ∈ T) : G.Adj a i := by
    have k : i ∈ anchors H X a := mem_anchors.mpr ⟨tm m,t.first _ m⟩
    rw [ea] at k
    exact (mem_anchors.mp k).2
  have r {i} (m : i ∈ T) : G.Adj b i := by
    have k : i ∈ anchors H X b := mem_anchors.mpr ⟨tm m,t.second _ m⟩
    rw [eb] at k
    exact (mem_anchors.mp k).2
  have both : x ∈ T ∧ y ∈ T := by
    by_contra out
    have cl : CliqueOn G T := by
      intro i m k n d
      exact (j.back (tm m) (tm n) (t.clique _ m _ n d)).resolve_right (by grind)
    exact h.non (descend h.crit h.frame h.ih (expose h.crit h.frame ga gb t.ne
      (fun _ m => s (tm m)) t.size cl (fun _ m => l m) (fun _ m => r m)))
  obtain ⟨w,m,o⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair ne).trans_lt (show 2 < T.card by rw [t.size]; decide))
  simp only [mem_insert,mem_singleton,not_or] at o
  have xw := (j.back (tm both.1) (tm m) (t.clique _ both.1 _ m (Ne.symm o.1))).resolve_right (by tauto)
  have yw := (j.back (tm both.2) (tm m) (t.clique _ both.2 _ m (Ne.symm o.2))).resolve_right (by tauto)
  have aw := l m
  have bw := r m
  have star : Common G S {w,a,b} x y := by
    refine ⟨insert_subset (s (tm m)) (insert_subset ga.1 (singleton_subset_iff.mpr gb.1)),
      by rw [card_insert_of_notMem (by simp [aw.ne.symm,bw.ne.symm]),card_pair t.ne],
      s j.xm,s j.ym,ne,no,?_,?_⟩
    · simpa using And.intro xw (And.intro (l both.1).symm (r both.1).symm)
    · simpa using And.intro yw (And.intro (l both.2).symm (r both.2).symm)
  have conn : ConnOn G {w,a,b} := by
    apply connOn_of_root (mem_insert_self ..)
    intro i im
    simp only [mem_insert,mem_singleton] at im
    rcases im with rfl|rfl|rfl
    · exact .refl
    · exact .single ⟨aw.symm,by simp⟩
    exact .single ⟨bw.symm,by simp⟩
  have hi := (star.shape h conn (fun hx hy =>
    no (h.frame.cluster hx hy ga ne (l both.1).symm (l both.2).symm))).1 w (by simp)
  have miss : ¬ G.Adj a b := fun e => t.missing (mem_anchors.mp
    (ea.symm ▸ (mem_anchors.mpr ⟨gb.1,e⟩ : b ∈ anchors G S a) : b ∈ anchors H X a)).2
  exact (miss (h.frame.cluster ga gb hi t.ne aw bw)).elim
end Join

theorem Least.twins [Finite V] (h : Least G S) (sub : R ⊂ S)
    (dx : degIn G R x ≤ 3) (dy : degIn G R y ≤ 3) (a : ForcedPair G R x y) :
    ∃ D ⊆ R, Common G S D x y ∧ CliqueOn G D ∧
      anchors G R x = D ∧ anchors G R y = D := by
  classical
  have e := a.missing (h.crit.colour_proper sub)
  obtain ⟨X,xr,H,le,ch,_⟩ := exists_criticalOn (e.bad a)
  have back {u v} (m : u ∈ X) (n : v ∈ X) (g : H.Adj u v) :=
    ((e.adj _ (xr m) _ (xr n)).mp (le g)).imp_right Sym2.eq_iff.mp
  have both : x ∈ X ∧ y ∈ X := by
    by_contra no
    apply ch.bad
    apply colOn_of_subgraph (h.crit.colour_proper sub) xr
    intro u m v n g
    exact (back m n g).resolve_right (by grind)
  obtain ⟨D,m,p,k⟩ := Join.triangle (show Join G H R X x y from ⟨xr,both.1,both.2,back⟩)
    h sub dx dy ch e.ne e.missing
  exact ⟨D,m,p,k,(eq_of_subset_of_card_le (fun i n => mem_anchors.mpr ⟨m n,p.l _ n⟩) (dx.trans p.size.ge)).symm,
    (eq_of_subset_of_card_le (fun i n => mem_anchors.mpr ⟨m n,p.r _ n⟩) (dy.trans p.size.ge)).symm⟩

end BK9.V3.Agreement
