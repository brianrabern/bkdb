import Reverse.Minimum
open Finset
namespace BK9.F
open MuleLemmas MuleLists Reverse
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem outer {K : Finset V} {n : ℕ} (h : G.IsNClique n K) {x : V} (hx : x ∈ K) :
    degIn G (univ \ K) x + n = G.degree x + 1 := by
  have ha := degIn_union (G := G) (sdiff_disjoint (s := K) (t := univ)) x
  rw [sdiff_union_of_subset (subset_univ K), degIn_univ] at ha
  have hc : CliqueOn G K := fun _ hu _ hv hne => h.isClique hu hv hne
  have hb := hc.degIn_add_one hx
  rw [h.card_eq] at hb
  omega

theorem eight_unique_low (m : Minimum G) {K : Finset V} (h : G.IsNClique 8 K)
    {a b : V} (ha : a ∈ K) (hb : b ∈ K) (da : G.degree a ≠ 9) (db : G.degree b ≠ 9) :
    a = b := by
  by_contra ab
  have g := m.childMinimal
  let R := univ \ K
  have one : ∀ v ∈ K, G.degree v ≠ 9 → ∃ x, anchors G R v = {x} := by
    intro v hv dv
    have h₁ := m.crit.le_degIn (mem_univ v)
    rw [degIn_univ] at h₁
    have h₂ := outer h hv
    have h₃ := m.degree_le v
    apply card_eq_one.mp
    change degIn G (univ \ K) v = 1
    omega
  obtain ⟨x, ax⟩ := one a ha da
  obtain ⟨y, by'⟩ := one b hb db
  obtain ⟨hx, hax⟩ := mem_anchors.mp (ax.symm ▸ mem_singleton_self x : x ∈ anchors G R a)
  obtain ⟨hy, hby⟩ := mem_anchors.mp (by'.symm ▸ mem_singleton_self y : y ∈ anchors G R b)
  have xy : x ≠ y := by
    intro he
    subst y
    have small := g.degIn_eight_le_one K h x (mem_sdiff.mp hx).2
    exact ab (card_le_one.mp small a (mem_anchors.mpr ⟨ha,hax.symm⟩)
      b (mem_anchors.mpr ⟨hb,hby.symm⟩))
  have bound : ∀ {u v}, v ∈ K → G.Adj v u → degIn G R u ≤ 8 := by
    intro u v hv e
    have hp : 0 < degIn G K u := card_pos.mpr ⟨v, mem_anchors.mpr ⟨hv, e.symm⟩⟩
    change degIn G (univ \ K) u ≤ 8
    have := deg_compl g K u
    omega
  have pr : R ≠ univ := fun he => (mem_sdiff.mp (show a ∈ R from he.symm ▸ mem_univ a)).2 ha
  obtain ⟨c, hc, hc', sepXY⟩ := g.exists_ne pr hx hy xy (bound ha hax) (bound hb hby)
  let P : Finset V := {a,b}
  have sub : P ⊆ K := insert_subset ha (singleton_subset_iff.mpr hb)
  have p2 : P.card = 2 := by simp [P,ab]
  have eq : R ∪ K \ P = univ \ P := by
    ext v
    simp only [R, mem_union, mem_sdiff, mem_univ, true_and]
    have := @sub v
    tauto
  have de : ∀ v ∈ K \ P, degIn G (R ∪ K \ P) v ≤ 7 := by
    intro v hv
    obtain ⟨vk,vp⟩ := mem_sdiff.mp hv
    rw [eq]
    have small := deg_compl g P v
    have both := le_degIn_of_subset (G := G) (v := v) (Subset.refl P)
      (fun u hu => h.isClique vk (sub hu) (fun e => vp (e.symm ▸ hu)))
    omega
  obtain ⟨d, hd, good⟩ := extend_greedy (show Good G c R from ⟨hc,hc'⟩)
    (disjoint_sdiff.mono_left (sdiff_subset (s := K) (t := P))) de
  rw [eq] at good
  have lost : ∀ v ∈ P, (anchors G (univ \ P) v \ (K \ P)).card ≤ 1 := by
    intro v hv
    have e : (anchors G (univ \ P) v \ (K \ P)) ⊆ anchors G R v := by
      intro w hw
      obtain ⟨hw, hn⟩ := mem_sdiff.mp hw
      obtain ⟨hw, he⟩ := mem_anchors.mp hw
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun wk =>
        hn (mem_sdiff.mpr ⟨wk, (mem_sdiff.mp hw).2⟩)⟩, he⟩
    refine (card_le_card e).trans ?_
    rcases mem_insert.mp hv with rfl | h'
    · rw [ax,card_singleton]
    · rw [mem_singleton.mp h',by',card_singleton]
  obtain ⟨i, -, hi⟩ := obstr g good ((K \ P).image d)
    (by have := card_image_le (f := d) (s := K \ P)
        rw [card_sdiff_of_subset sub, h.card_eq, p2] at this
        omega) (fun s hs => mem_image_of_mem d hs) lost
  have same : ∀ v ∈ P, ∀ u, anchors G R v = {u} → c u = i := by
    intro v hv u hu
    obtain ⟨t, tp, tn, vt, ti⟩ := hi v hv
    have tr : t ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun tk => tn (mem_sdiff.mpr ⟨tk,tp⟩)⟩
    have tu : t = u := mem_singleton.mp (hu ▸ (mem_anchors.mpr ⟨tr,vt⟩ : t ∈ anchors G R v))
    exact tu ▸ (hd t tr).symm.trans ti
  exact sepXY ((same a (by simp [P]) x ax).trans (same b (by simp [P]) y by').symm)

theorem eight_high (m : Minimum G) {K : Finset V} (h : G.IsNClique 8 K) :
    ∃ Q ⊆ K, G.IsNClique 7 Q ∧ ∀ v ∈ Q, G.degree v = 9 := by
  obtain ⟨x, hx, rest⟩ : ∃ x ∈ K, ∀ v ∈ K, v ≠ x → G.degree v = 9 := by
    by_cases low : ∃ x ∈ K, G.degree x ≠ 9
    · obtain ⟨x,hx,dx⟩ := low
      exact ⟨x,hx, fun v hv ne => by_contra fun dv => ne (eight_unique_low m h hv hx dv dx)⟩
    push Not at low
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by rw [h.card_eq]; decide)
    exact ⟨x,hx,fun v hv _ => low v hv⟩
  refine ⟨K.erase x,erase_subset _ _,⟨?_, by rw [card_erase_of_mem hx,h.card_eq]⟩,
    fun v hv => rest v (mem_erase.mp hv).2 (mem_erase.mp hv).1⟩
  exact fun _ ha _ hb => h.isClique (mem_erase.mp ha).2 (mem_erase.mp hb).2
end BK9.F
