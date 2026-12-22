import ThreeTipsData
import InactiveStatic

/-! A353 v2 VIII §5 to XII §§2–3. Supply the labelled-tip data before
any identification, and apply the checked inactive reduction. -/

namespace BK9.V3.Partition.WitnessGroups
open Finset Inactive Static

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  (s : WitnessGroups G J p q D W U T)
include s

theorem tip_mate (lab : q.right i = some (R,u)) (yr : y ∈ R) (zr : z ∈ R)
    (active_z : z ∈ active J W U) :
    (∀ v ∈ R.erase y, v ≠ z → v ∈ lowPart J 4 W) ∧
    (∀ v ∈ R.erase y, v ≠ z → J.Adj z v) ∧
    ((group (activeGroups G J q.B W U) z).card = 1 ∨
      ((group (activeGroups G J q.B W U) z).card = 2 ∧
      ∃ w ∈ oppositeNode G J q.B W U (group (activeGroups G J q.B W U) z),
        w ∈ countedContacts G q.B y)) := by
  obtain ⟨zw,high⟩ := mem_filter.mp (mem_sdiff.mp active_z).1
  obtain ⟨_,low,cl⟩ := s.full.protected_mates s.min s.tied zw high.ge lab zr
  refine ⟨fun _ hv ne => low (mem_erase.mpr ⟨ne,(mem_erase.mp hv).2⟩),
    fun _ hv ne => cl _ zr _ (mem_erase.mp hv).2 ne.symm,?_⟩
  have c : Protected G q.flip i z R :=
    ⟨s.tied.filled.flip,s.high (mem_sdiff.mp active_z).1,⟨u,lab⟩,zr⟩
  rw [s.group_eq active_z,s.node_eq active_z]
  rcases c.group_cases s.min s.stable yr with one | ⟨two,count,w,hw,adj⟩
  · exact .inl one
  exact .inr ⟨two,w,hw,mem_inter.mpr ⟨mem_anchors.mpr ⟨(mem_anchors.mp hw).1,adj⟩,
    mem_biUnion.mpr ⟨_,count,hw⟩⟩⟩

/-- No separation or cap input is used in the nonlarge case. -/
theorem tip (hx : x ∈ active J W U) (small : ¬ Large G x)
    (size : (highGroup G q.B x).card = 3) :
    ∃ y L, Tip J W (activeGroups G J q.B W U) U T (oppositeNode G J q.B W U)
      (countedContacts G q.B) (highGroup G q.B x) x y L := by
  obtain ⟨xw,high⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  obtain ⟨off,y,yg,low,onLabel,fourH,_,only⟩ :=
    s.full.nonlarge_three s.min s.tied xw high.ge small size
  unfold Off at onLabel
  push Not at onLabel
  obtain ⟨i,R,z,lab,yr⟩ := onLabel
  have label := s.stable.right.label _ _ _ lab
  obtain ⟨yw,ly⟩ := mem_filter.mp low
  have sat := eq_of_subset_of_card_le
    ((s.full.anchors_le y).trans (filter_subset_filter (G.Adj y) s.full.sub))
    (show degIn G q.H y ≤ degIn J W y by omega)
  have mate (v) (hv : v ∈ R.erase y) : v ∈ anchors J W y := by
    obtain ⟨ne,vr⟩ := mem_erase.mp hv
    rw [sat]
    exact mem_anchors.mpr ⟨label.sub vr,label.four.isClique yr vr ne.symm⟩
  have sub : R.erase y ⊆ W := fun _ h => (mem_anchors.mp (mate _ h)).1
  refine ⟨y,R.erase y,yg,low,sub,by rw [card_erase_of_mem yr,label.four.card_eq],
    fun h => off i R z lab (mem_erase.mp h).2,
    fun _ h => (mem_anchors.mp (mate _ h)).2,?_,?_,?_,?_,?_,?_⟩
  · rw [insert_erase yr]
    exact fun _ hu => s.label_same lab hu
  · intro A ha sz
    exact disjoint_left.mpr fun _ h k => label.nonlarge s.min
      (mem_erase.mp h).2 (s.eight_large ha sz _ k)
  · intro u hu a ha b hb ua ub ab
    apply or_iff_not_imp_left.mpr
    intro miss
    by_contra no
    exact s.full.critical.two_omissions s.full.edges
      (fun _ h => s.full.upper s.stable.primary.flip (s.min.degree_le _) h)
      (sub hu) (sub ha) (sub hb) ab
      (label.four.isClique (mem_erase.mp hu).2 (mem_erase.mp ha).2 ua)
      (label.four.isClique (mem_erase.mp hu).2 (mem_erase.mp hb).2 ub) miss no
  · rw [s.node_eq hx]
    intro v hv
    obtain ⟨h,k⟩ := mem_inter.mp hv
    obtain ⟨C,hc,vc⟩ := mem_biUnion.mp k
    exact only _ hc _ vc (mem_anchors.mp h).2
  · exact fun _ hR ne => s.node_apart (mem_image_of_mem _ hx) hR ne.symm
  exact fun _ h => s.tip_mate lab yr (mem_erase.mp h).2

theorem threes (bounds : GroupBounds G J p q D W U) :
    Threes J W (activeGroups G J q.B W U) U T (oppositeNode G J q.B W U)
      (countedContacts G q.B) := by
  intro Q hQ size a ha b hb diff miss
  by_cases big : ∃ x ∈ Q, x ∈ active J W U ∧ Large G x
  · obtain ⟨x,xq,hx,large⟩ := big
    rw [s.own hQ xq hx] at ha hb
    obtain ⟨oa,za⟩ := s.missing_zero bounds hx large ha hb diff miss
    obtain ⟨ob,zb⟩ := s.missing_zero bounds hx large hb ha diff.symm (fun e => miss e.symm)
    exact .inl ⟨oa,ob,za,zb⟩
  right
  intro x xq hx
  have small : ¬ Large G x := fun h => big ⟨x,xq,hx,h⟩
  rw [s.own hQ xq hx] at size ⊢
  exact s.tip hx small size

/-- XII §3 for the original witness, conditional on the remaining VIII
transport estimates and the final static exclusion of XI. -/
theorem ore_of_static (bounds : GroupBounds G J p q D W U)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) : FiveOreOn J W :=
  (s.data bounds).ore_of_static (s.threes bounds) exclude

end BK9.V3.Partition.WitnessGroups
