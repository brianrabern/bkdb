import InactiveDisplays

/-! XII §3. Partial identification. D records the inactive labels already removed.
Only edges with an unmarked end need to be traced back to the original graph. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}
variable {D : Finset V} {Y : V → V} [DecidableRel H.Adj]

structure Stage (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) (Y : V → V) (D : Finset V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) : Prop extends Displays G S P U T Y where
  done : D ⊆ U
  shore : X = S \ labels D T
  survivor : CriticalOn H X
  limit : ∀ v ∈ X, degIn H X v ≤ 5
  reverse : FiveOreOn H X → FiveOreOn G S
  invariant : potential H X = potential G S
  degree : ∀ v ∈ X, degIn H X v = if v ∈ D.image Y then 4 else degIn G S v
  old : ∀ v ∈ X, ∀ u ∈ X, G.Adj v u → H.Adj v u
  source : ∀ v ∈ X, ∀ u ∈ X, u ∉ D.image Y → H.Adj v u →
    G.Adj v u ∨ ∃ q ∈ D, Y q = v ∧ G.Adj q u

namespace Stage
variable (m : Stage G S P U T Y D H X)
include m

theorem xs : X ⊆ S := by rw [m.shore]; exact sdiff_subset

theorem kept (hv : v ∈ active G S U) : v ∈ X := by
  rw [m.shore]
  refine mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1,?_⟩
  intro k
  obtain ⟨r,hr,b⟩ := mem_biUnion.mp k
  exact m.active_off hv (mem_biUnion.mpr ⟨r,m.done hr,b⟩)

theorem unmarked (hl : v ∈ labels U T) : v ∉ D.image Y := by
  intro k
  obtain ⟨r,hr,rfl⟩ := mem_image.mp k
  exact m.active_off (m.live (m.done hr)) hl

theorem next_four (hq : q ∈ U) (out : q ∉ D) : four T q ⊆ X := by
  rw [m.shore]
  intro v hv
  refine mem_sdiff.mpr ⟨m.four_sub hq hv,?_⟩
  intro k
  obtain ⟨r,hr,b⟩ := mem_biUnion.mp k
  exact disjoint_left.mp (m.apart _ hq _ (m.done hr) (fun e => out (e ▸ hr))) hv b

theorem fresh (hq : q ∈ U) (out : q ∉ D) : Y q ∉ D.image Y := by
  intro k
  obtain ⟨r,hr,e⟩ := mem_image.mp k
  exact out (m.inj (m.done hr) hq e ▸ hr)

theorem next_tip (hq : q ∈ U) (out : q ∉ D) : LowTriangle H X (T q) (Y q) q := by
  have t := m.tips _ hq
  have ys := m.kept (m.live hq)
  have sub := m.next_four hq out
  have qr := sub (mem_insert_self ..)
  have keep : T q ⊆ X := (subset_insert ..).trans sub
  refine ⟨t.size,?_,fun _ i _ j n => m.old _ (keep i) _ (keep j) (t.clique _ i _ j n),
    ys,qr,t.ne,?_,fun _ h => m.old _ ys _ (keep h) (t.first _ h),
    fun _ h => m.old _ qr _ (keep h) (t.second _ h)⟩
  · intro v hv
    refine mem_filter.mpr ⟨keep hv,?_⟩
    rw [m.degree _ (keep hv),(mem_filter.mp (t.low hv)).2,ite_self]
  intro e
  rcases m.source _ ys _ qr (m.unmarked (mem_biUnion.mpr ⟨q,hq,mem_insert_self ..⟩)) e with
    k | ⟨r,hr,eq,_⟩
  · exact t.missing k
  exact m.fresh hq out (mem_image.mpr ⟨r,hr,eq⟩)

theorem step (hq : q ∈ U) (out : q ∉ D)
    [DecidableRel (LowTriangle.reduced H X (T q) (Y q) q).Adj] :
    Stage G S P U T Y (insert q D) (LowTriangle.reduced H X (T q) (Y q) q)
      (insert (Y q) (LowTriangle.rest X (T q) (Y q) q)) := by
  let R := LowTriangle.rest X (T q) (Y q) q
  have t := m.next_tip hq out
  have sub : R ⊆ X := sdiff_subset
  have no (v) (hv : v ∈ R) : v ≠ Y q :=
    fun eq => (mem_sdiff.mp hv).2 (mem_insert.mpr (.inl eq))
  have j := t.reverse_join m.survivor
  have d := t.degrees m.survivor (m.limit _ t.hx) (m.limit _ t.hy)
  refine ⟨m.toDisplays,insert_subset hq m.done,?_,t.critical m.survivor,t.cap m.survivor m.limit,
    fun k => m.reverse (t.reverse_ore m.survivor k),
    (t.potential_preserved m.survivor).symm.trans m.invariant,?_,?_,?_⟩
  · have yy : Y q ∈ X := t.hx
    have notin : Y q ∉ four T q := t.x_not
    have eq : insert (Y q) R = X \ four T q := by
      ext v
      simp only [R,LowTriangle.rest,mem_insert,mem_sdiff]
      simp only [mem_insert,four] at notin
      grind
    change insert (Y q) R = _
    rw [eq,m.shore,labels,labels,biUnion_insert]
    ext; simp only [mem_sdiff,mem_union]; tauto
  · intro v hv
    rw [image_insert]
    rcases mem_insert.mp hv with eq | h
    · subst v
      rw [ite_eq_left (mem_insert_self ..)]
      exact d.2.2.2.2.1
    rw [← d.2.2.2.2.2 _ h,m.degree _ (sub h)]
    simp only [mem_insert,no _ h,false_or]
  · intro v hv u hu e
    rcases mem_insert.mp hv with eq | vr <;> rcases mem_insert.mp hu with eq' | ur
    · exact (e.ne (eq.trans eq'.symm)).elim
    · subst v
      exact (j.split _ ur).mpr (.inl (m.old _ t.hx _ (sub ur) e))
    · subst u
      exact ((j.split _ vr).mpr (.inl (m.old _ t.hx _ (sub vr) e.symm))).symm
    exact (j.interior _ vr _ ur).mpr (m.old _ (sub vr) _ (sub ur) e)
  intro v hv u hu fresh' e
  rw [image_insert,mem_insert,not_or] at fresh'
  have ur := (mem_insert.mp hu).resolve_left fresh'.1
  have inherit (w) (wx : w ∈ X) (edge : H.Adj w u) :
      G.Adj w u ∨ ∃ r ∈ insert q D, Y r = w ∧ G.Adj r u := by
    rcases m.source _ wx _ (sub ur) fresh'.2 edge with g | ⟨r,hr,k⟩
    · exact .inl g
    exact .inr ⟨r,mem_insert_of_mem hr,k⟩
  rcases mem_insert.mp hv with eq | vr
  · subst v
    rcases (j.split _ ur).mp e with a | b
    · exact inherit _ t.hx a
    rcases m.source _ t.hy _ (sub ur) fresh'.2 b with g | ⟨r,hr,k,_⟩
    · exact .inr ⟨q,mem_insert_self ..,rfl,g⟩
    exact (m.unmarked (v := q) (mem_biUnion.mpr ⟨q,hq,mem_insert_self ..⟩)
      (mem_image.mpr ⟨r,hr,k⟩)).elim
  exact inherit _ (sub vr) ((j.interior _ vr _ ur).mp e)

end Stage

theorem Displays.reduce (m : Displays G S P U T Y) (sub : D ⊆ U) :
    ∃ X, ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, Stage G S P U T Y D H X := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨S,G,inferInstance,m,sub,by simp [labels],m.critical,m.cap,id,rfl,?_,
      fun _ _ _ _ => id,fun _ _ _ _ _ e => .inl e⟩
    simp
  | @insert q D no ih =>
    obtain ⟨hq,h⟩ := insert_subset_iff.mp sub
    obtain ⟨X,H,dec,s⟩ := ih h
    exact ⟨_,_,_,s.step hq no⟩

end BK9.V3.Inactive
