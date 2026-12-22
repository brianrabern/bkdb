import Partition.FreeOption

/-! # A353 v2 VI §3. A previous departure supplies permission on a current label -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r : Position V} {Q R : Finset V}

theorem Regular.depart_permission (a : Regular G p i y) (m : Reverse.Minimum G)
    (g : Stable G p) (step : Move G p q) (own : y ∈ p.B) (gone : y ∉ q.B)
    (sub : Q ⊆ actual G p i) (five : G.IsNClique 5 Q) (yq : y ∈ Q) :
    Permitted G Q y := by
  have small := actual_small m g.toReady a.mem
  have walk : ReflTransGen (Move G) p q := .single step
  obtain ⟨U,z,lab,yu⟩ := a.on_label m g own
  have old := g.left.label _ _ _ lab
  rcases step with ⟨r,act,reg⟩ | first | other
  · rw [← reg.1] at gone
    rcases act with loc | loc
    · cases loc with
      | fill => exact (gone (mem_insert_of_mem own)).elim
      | deletion w _ _ off =>
        by_cases same : y = w
        · exact (off i U z lab (same ▸ yu)).elim
        exact (gone (mem_erase.mpr ⟨same,own⟩)).elim
      | large w v _ big =>
        have ne : y ≠ w := fun e => small (e.symm ▸ big)
        exact (gone (mem_insert_of_mem (mem_erase.mpr ⟨ne,own⟩))).elim
      | release w v hole _ no ok eq allow =>
        have same : y = v := by
          by_contra diff
          exact gone (mem_erase.mpr ⟨diff,mem_insert_of_mem own⟩)
        subst v
        have hit := g.primary.replaces m hole no ok eq old.sub old.four yu old.record
        have prior := allow _ (insert_subset_insert w old.sub) (old.four.insert hit)
        have after : q.left i = some ((insert w U).erase y,y) :=
          reg.2.2.2.1.keep i _ _ (by simp [revise,lab,yu])
        have wk := actual_in walk after (mem_erase.mpr ⟨(hit _ yu).ne,mem_insert_self _ _⟩)
        exact prior.transfer m (g.terminal.actual_clique m g.toReady i)
          (insert_subset wk (actual_in .refl lab)) sub five yq
    exact (gone (loc.keep_right m g.flip.toGood own small)).elim
  · exact (gone (first.keeps_left m g a own)).elim
  exact (gone (other.keeps_right m g.flip (by simpa using a) own)).elim

theorem Regular.permission (a : Regular G p i y) (m : Reverse.Minimum G)
    (g : Stable G p) (walk : ReflTransGen (Move G) p q) (own : y ∈ p.B) (gone : y ∉ q.B)
    (sub : Q ⊆ actual G p i) (five : G.IsNClique 5 Q) (yq : y ∈ Q) :
    Permitted G Q y := by
  induction walk with
  | refl => exact (gone own).elim
  | @tail r _ up step ih =>
    by_cases still : y ∈ r.B
    · exact (a.reached g up).depart_permission m (g.reached m up) step still gone
        (by rw [← g.actual_eq up]; exact sub) five yq
    exact ih still

theorem Ordinary.option_permission (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) (yr : y ∈ R) (o : OptionAt G p q y) :
    Permitted G (insert x R) y := by
  obtain ⟨mem,active,sub⟩ := a.reference m c.toBest
  have g := c.first.toStable
  have ym : y ∈ insert x R := mem_insert_of_mem yr
  by_cases special : Special G p i y
  · obtain ⟨⟨A,tr,_⟩,_⟩ := special.data m g
    exact tr.permits m (insert_subset mem sub) a.unique.five ym
  obtain ⟨_,_,r,walk,gone⟩ := o.data m c
  have reg : Regular G p i y := ⟨sub yr,active,special⟩
  exact (reg.reached g c.path).permission m (c.stable m)
    ((g.terminal _ c.path).trans walk) ((a.record (c.stable m).toGood).sub yr) gone
    (by rw [← g.actual_eq c.path]; exact insert_subset mem sub) a.unique.five ym

theorem Ordinary.option_release (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) (yr : y ∈ R) (o : OptionAt G p q y) :
    ∃ r, Restricted G p q r ∧ r.B = (insert x q.B).erase y ∧ r.H = q.H ∧
      r.left i = some ((insert x R).erase y,y) := by
  obtain ⟨mem,_,sub⟩ := a.reference m c.toBest
  exact a.restricted m c.toBest yr (o.data m c).1 (a.option_permission m c yr o)
    (c.first.toStable.release_coverage m mem (o.cover m c (sub yr)) q.B)

end BK9.V3.Partition
