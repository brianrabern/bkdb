import NoAmbientTriangle

/-! # Exterior contacts of a high at a terminal in N -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {G K J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj] [DecidableRel J.Adj]
    {S R T Z : Finset V} {t : V → Finset V} {m : V → V} {h j u v w : V}
    (p : MarkReduction G S Z t m K R)
include p

namespace MarkReduction

theorem project_neighbor (hh : HighAt K R h) (ws : w ∈ S) (hw : G.Adj h w) :
    ∃ v ∈ R, markRep Z m v w ∧ K.Adj h v := by
  obtain ⟨hr,ho,_⟩ := p.high_iff.mp hh
  have ex : ∃ v ∈ R, markRep Z m v w := by
    by_cases yes : ∃ v ∈ Z, w = m v
    · obtain ⟨v,hv,eq⟩ := yes
      exact ⟨v,p.marks hv,.inr ⟨hv,eq⟩⟩
    · refine ⟨w,(p.support _).mpr ⟨ws,?_⟩,.inl rfl⟩
      intro x hx
      have ne : h ≠ x := fun eq => ho (eq.symm ▸ hx)
      have ext := p.external hx hr ne (show markRep Z m h h from .inl rfl)
      exact ⟨fun eq => yes ⟨_,hx,eq⟩,fun wt => (p.family.terminal _ hx).no_cross wt ext hw.symm⟩
  obtain ⟨v,vr,rep⟩ := ex
  exact ⟨v,vr,rep,(p.lifts.edge _ hr _ vr).mpr ⟨_,_,.inl rfl,rep,hw⟩⟩

theorem contact_apart (d : LowTriangle K R T h j) (hh : HighAt K R h)
    (takes : ∀ x ∈ T ∩ Z, G.Adj (m x) h)
    (ut : u ∈ T \ Z)
    (wa : w ∈ (anchors G S h \ (T ∩ Z).image m) \ (T \ Z)) : ¬ G.Adj u w := by
  intro uw
  obtain ⟨wa,wo⟩ := mem_sdiff.mp wa
  obtain ⟨wh,wn⟩ := mem_sdiff.mp wa
  obtain ⟨ws,hw⟩ := mem_anchors.mp wh
  obtain ⟨v,vr,rep,hv⟩ := p.project_neighbor hh ws hw
  obtain ⟨ut,uo⟩ := mem_sdiff.mp ut
  have ur := (mem_filter.mp (d.low ut)).1
  have mem : v ∈ anchors K R u := mem_anchors.mpr
    ⟨vr,(p.lifts.edge _ ur _ vr).mpr ⟨_,_,.inl rfl,rep,uw⟩⟩
  rw [d.neighbors ut] at mem
  have vt : v ∈ T := by
    have inc := (mem_erase.mp mem).2
    exact (mem_insert.mp ((mem_insert.mp inc).resolve_left hv.ne.symm)).resolve_left
      fun eq => d.missing (eq ▸ hv)
  by_cases vz : v ∈ Z
  · have mark := mem_inter.mpr ⟨vt,vz⟩
    have eq := (p.lifts.unique _ d.hx _ vr _ _ _ _ (.inl rfl) rep hw
      (.inl rfl) (.inr ⟨vz,rfl⟩) (takes _ mark).symm).2
    exact wn (mem_image.mpr ⟨v,mark,eq.symm⟩)
  · have eq := rep.resolve_right fun i => vz i.1
    exact wo (eq.symm ▸ mem_sdiff.mpr ⟨vt,vz⟩)

/-- Both reservation tests use this result. With one mark there are four
remaining neighbours of h. With two marks there are three. In either case
the ambient graph has no triangle on the remaining neighbours. -/
theorem contact_rows (d : LowTriangle K R T h j) (nonempty : (T ∩ Z).Nonempty)
    (takes : ∀ x ∈ T ∩ Z, G.Adj (m x) h)
    (inc : G ≤ J) (cap : ∀ v ∈ S, degIn J S v ≤ 5) :
    let A := anchors G S h \ (T ∩ Z).image m
    A.card + (T ∩ Z).card = 5 ∧ T \ Z ⊆ A ∧ (A \ (T \ Z)).card = 2 ∧
    ¬ ∃ Q ⊆ A, J.IsNClique 3 Q := by
  classical
  let A := anchors G S h \ (T ∩ Z).image m
  have hh : HighAt K R h :=
    ⟨d.hx,(d.degrees p.critical (p.cap _ d.hx) (p.cap _ d.hy)).1⟩
  obtain ⟨_,ho,_,dh⟩ := p.high_iff.mp hh
  have incM : (T ∩ Z).image m ⊆ anchors G S h := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_anchors.mpr ⟨(p.family.terminal _ (mem_inter.mp hx).2).hy,(takes _ hx).symm⟩
  have inj : Set.InjOn m ↑(T ∩ Z) :=
    fun _ ha _ hb => p.family.mates_injective (mem_inter.mp ha).2 (mem_inter.mp hb).2
  have size : A.card + (T ∩ Z).card = 5 := by
    have eq := card_sdiff_add_card_eq_card incM
    rw [card_image_of_injOn inj] at eq
    exact eq.trans dh
  have sub : T \ Z ⊆ A := by
    intro u hu
    obtain ⟨ut,uo⟩ := mem_sdiff.mp hu
    have ur := (mem_filter.mp (d.low ut)).1
    refine mem_sdiff.mpr ⟨mem_anchors.mpr ⟨p.sub ur,
      (p.unmarked d.hx ur ho uo).mp (d.first _ ut)⟩,?_⟩
    intro mem
    obtain ⟨x,hx,eq⟩ := mem_image.mp mem
    exact (((p.support _).mp ur).2 _ (mem_inter.mp hx).2).1 eq.symm
  have := card_sdiff_add_card_inter T Z
  have := card_sdiff_add_card_eq_card sub
  have := d.size
  have := card_pos.mpr nonempty
  have right : (A \ (T \ Z)).card = 2 := by omega
  have left : (T \ Z).card ≤ 2 := by omega
  have within : A ⊆ S := sdiff_subset.trans (filter_subset ..)
  exact ⟨size,sub,right,p.original.no_triangle_across inc cap within left right.le
    (fun _ hu _ hw => p.contact_apart d hh takes hu hw)⟩

end MarkReduction
end BK9.V3
