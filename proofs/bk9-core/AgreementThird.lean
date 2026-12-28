import AgreementIntersection

/-! Two separated connections between agreeing ends force a degree
constraint beyond their exterior. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T C J : Finset V} {F : Finset (Finset V)} {x y z : V} {c : V → ℕ}

namespace Bundle

/-- Through one piece one can prescribe any available color at x if z
has two options. The rest of the exterior stays put. -/
theorem prescribe (q : Bundle G J C {C} x z) (hc : FourOn G (Common.off J C x z) c)
    (dz : degIn G J z ≤ 3) {k} (m : k ∈ Grid.free G (Common.off J C x z) c x) :
    ∃ f, FourOn G J f ∧ f x = k ∧ ∀ i ∈ Common.off J C x z, f i = c i := by
  obtain ⟨E,h,l⟩ := q.budget hc
  have cap : 2 ≤ #(Grid.free G (Common.off J C x z) c z) := by
    have d : #((anchors G (Common.off J C x z) z).image c) ≤ degIn G (J \ C) z :=
      card_image_le.trans (degIn_mono sdiff_subset z)
    have sum := degIn_union (G := G) (disjoint_sdiff (s := C) (t := J)) z
    rw [union_sdiff_of_subset q.sub,q.second C (mem_singleton_self _)] at sum
    apply le_trans _ (le_card_sdiff ..)
    rw [card_range]
    omega
  obtain ⟨a,u⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) cap)
  obtain ⟨b,v,ne⟩ := exists_mem_ne cap a
  have good : ∃ b ∈ Grid.free G (Common.off J C x z) c z, signal k b ∉ E := by
    by_contra! no
    rw [card_singleton] at h
    have eq := card_le_one.mp h _ (no _ u) _ (no _ v)
    have t : a ∈ signal k a ↔ a ∈ signal k b := by rw [eq]
    simp only [mem_signal] at t
    tauto
  obtain ⟨b,n,o⟩ := good
  obtain ⟨f,g,r,_,t⟩ := l k m b n o
  exact ⟨f,g,r,t⟩

theorem third (p : Bundle G R T F x y) (size : F.card = 2)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (col : ColOn G R 4)
    (q : Bundle G (insert x (Common.off R T x y)) C {C} x z)
    (yc : degIn G C y = 0) (yz : ¬ G.Adj y z) :
    4 ≤ degIn G (Common.off R T x y) z := by
  let W := Common.off R T x y
  let J := insert x W
  let B := Common.off J C x z
  have wj : W ⊆ J := subset_insert ..
  have xw : x ∉ W := by simp [W,Common.off]
  have bw : B ⊆ W := by
    intro i m
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    exact (mem_insert.mp (mem_sdiff.mp u).1).resolve_left (fun e => v (by simp [e]))
  have js : J ⊆ R \ T := insert_subset p.mx sdiff_subset
  have keep : anchors G W y ⊆ B := by
    intro i m
    obtain ⟨n,e⟩ := mem_anchors.mp m
    have nx : i ≠ x := fun u => xw (u ▸ n)
    have nz : i ≠ z := fun u => yz (u ▸ e)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨wj n,fun t =>
      (show 0 < degIn G C y from degIn_pos_iff.mpr ⟨i,t,e⟩).ne' yc⟩,by simp [nx,nz]⟩
  obtain ⟨c,v,g⟩ := col
  have hc : FourOn G W c := (show FourOn G R c from ⟨v,g⟩).restrict
    (sdiff_subset.trans sdiff_subset) (fun _ _ _ _ e => e)
  have few : #(Grid.free G W c y) ≤ 2 := by
    rw [← p.palette dx dy size.ge a hc]
    exact p.twoFree size dx dy a hc
  have many : 3 ≤ #(Grid.free G B c x) := by
    have d : #((anchors G B x).image c) ≤ degIn G (J \ C) x :=
      card_image_le.trans (degIn_mono sdiff_subset x)
    have s := degIn_union (G := G) (disjoint_sdiff (s := C) (t := J)) x
    rw [union_sdiff_of_subset q.sub,q.first C (mem_singleton_self _)] at s
    have l := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) x
    rw [union_sdiff_of_subset p.sub,p.degree x p.first,size] at l
    change degIn G J x = 1 + degIn G (J \ C) x at s
    have h := degIn_mono (G := G) js x
    apply le_trans _ (le_card_sdiff ..)
    rw [card_range]
    omega
  obtain ⟨k,m,n⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt few many)
  by_contra! bad
  have eq : anchors G J z = anchors G W z := by
    ext i
    simp only [mem_anchors,J,mem_insert]
    have no : ¬ G.Adj z x := fun e => q.miss e.symm
    grind
  have cap : degIn G J z ≤ 3 := by rw [degIn,eq]; exact Nat.le_of_lt_succ bad
  obtain ⟨f,b,l,t⟩ := q.prescribe (hc.restrict bw (fun _ _ _ _ e => e)) cap m
  have w := b.restrict wj (fun _ _ _ _ e => e)
  have fx : k ∈ Grid.free G W f x := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun r => ?_⟩
    obtain ⟨i,u,e⟩ := mem_image.mp r
    obtain ⟨s,j⟩ := mem_anchors.mp u
    exact b.valid _ (mem_insert_self ..) _ (wj s) j (l.trans e.symm)
  rw [p.palette dx dy size.ge a w] at fx
  apply n
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun r => (mem_sdiff.mp fx).2 ?_⟩
  obtain ⟨i,u,e⟩ := mem_image.mp r
  exact mem_image.mpr ⟨i,u,(t i (keep u)).trans e⟩
end Bundle
end BK9.V3.Agreement
