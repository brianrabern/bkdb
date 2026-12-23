import InactiveEight

/-! XII §2. Each retained active high pays for itself. If its group has size
four, at least one group edge crosses the cut and is not an outgoing receipt. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}

namespace Project
variable (p : Project G S P U T q a b H X)
include p

variable [DecidableRel H.Adj] [Finite V]

theorem pay (hv : v ∈ X ∩ active G S U) :
    1 + degIn (exterior G P) (S \ X) v ≤ cost G S P U T v + degIn G (S \ X) v := by
  obtain ⟨vx,va⟩ := mem_inter.mp hv
  rw [cost,ite_eq_left va]
  obtain ⟨h,g⟩ := p.own va
  have sub : anchors (exterior G P) (S \ X) v ⊆ anchors G (S \ X) v := fun _ k =>
    mem_anchors.mpr ⟨(mem_anchors.mp k).1,(mem_anchors.mp k).2.1⟩
  by_cases f : (group P v).card = 4
  · obtain ⟨u,hu,miss⟩ := not_subset.mp (p.no_whole (mem_filter.mpr ⟨h,f⟩))
    have strict : anchors (exterior G P) (S \ X) v ⊂ anchors G (S \ X) v := by
      refine ⟨sub,fun k => ?_⟩
      have e := p.star _ h _ g va _ hu (fun eq => miss (eq ▸ vx))
      exact (mem_anchors.mp (k (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨p.support _ h hu,miss⟩,e⟩))).2.2 hu
    unfold degIn
    have := card_lt_card strict
    omega
  have := card_le_card sub
  have := p.size _ h
  unfold degIn
  omega

theorem price :
    (X ∩ active G S U).card + outgoing G S P U X + crossing G (S \ X) (X \ active G S U)
      ≤ total G S P U T X + cut G S X := by
  have le := sum_le_sum (fun _ h => p.pay h)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
  have w := sum_le_sum_of_subset (f := cost G S P U T)
    (show X ∩ active G S U ⊆ X from inter_subset_left)
  have eq := sum_union (f := degIn G (S \ X))
    (show Disjoint (X ∩ active G S U) (X \ active G S U) from
      disjoint_sdiff.mono_left inter_subset_right)
  rw [show (X ∩ active G S U) ∪ (X \ active G S U) = X by ext; simp] at eq
  unfold total outgoing cut crossing
  omega

theorem five :
    X.card = 5 ∧ (X ∩ active G S U).card = 3 ∧ crossing G (S \ X) (X \ active G S U) = 0 := by
  have := p.counts p.whole
  have := p.cut_lower
  have := p.price
  have := p.bounds
  have := p.bounds.1.order
  omega

theorem endpoint (vx : v ∈ X) (e : v = a ∨ v = b) : v ∈ active G S U := by
  by_contra no
  obtain ⟨w,hw,g⟩ := p.paid e
  have pos : 0 < degIn G (S \ X) v := degIn_pos_iff.mpr ⟨w,p.out hw,g⟩
  have le : degIn G (S \ X) v ≤ crossing G (S \ X) (X \ active G S U) :=
    single_le_sum (f := degIn G (S \ X)) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨vx,no⟩)
  rw [p.five.2.2] at le
  omega

theorem impossible : False := by
  obtain ⟨sz,n,_⟩ := p.five
  obtain ⟨w,hw,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < (X ∩ active G S U).card by rw [card_pair p.ne,n]; omega)
  obtain ⟨wx,wa⟩ := mem_inter.mp hw
  simp only [mem_insert,mem_singleton,not_or] at miss
  have same (v) (vx : v ∈ X) (ne : w ≠ v) (va : v ∈ active G S U) : v ∈ group P w := by
    apply p.separate _ wa _ va
    by_contra no
    exact (p.new_edge wx vx (p.crit.five_clique sz _ wx _ vx ne) no).elim
      (fun h => miss.1 h.1) (fun h => miss.2 h.1)
  have ha := p.endpoint p.ax (.inl rfl)
  have hb := p.endpoint p.bx (.inr rfl)
  exact (p.forced.missing (p.critical.colour_proper p.smaller)).missing
    (p.star _ (p.own wa).1 _ (same _ p.ax miss.1 ha) ha _ (same _ p.bx miss.2 hb) p.ne)

end Project

variable [Finite V]

theorem Pair.impossible (p : Pair G S P U T q a b) : False := by
  classical
  obtain ⟨X,away,H,crit,h⟩ := p.extract
  exact Project.impossible (show Project G S P U T q a b H X from ⟨p,away,crit,h⟩)

namespace Data
variable (m : Data G S P U T)
include m

theorem agreement (hq : q ∈ U) : ∃ y ∈ S \ four T q, ∀ v ∈ T q, G.Adj y v := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (T q).card by rw [m.three _ hq]; decide)
  obtain ⟨y,hy,e⟩ := degIn_pos_iff.mp (show 0 < degIn G (S \ four T q) u by
    rw [m.outside hq hu]; decide)
  refine ⟨y,hy,?_⟩
  intro v hv
  obtain ⟨z,hz,k⟩ := degIn_pos_iff.mp (show 0 < degIn G (S \ four T q) v by
    rw [m.outside hq hv]; decide)
  have eq : y = z := by
    by_contra ne
    exact Pair.impossible (show Pair G S P U T q y z from
      ⟨m,hq,hy,hz,ne,⟨u,hu,e.symm⟩,⟨v,hv,k.symm⟩⟩)
  exact eq.symm ▸ k.symm

theorem display (hq : q ∈ U) : ∃ y, LowTriangle G S (T q) y q := by
  obtain ⟨y,hy,all⟩ := m.agreement hq
  obtain ⟨ys,out⟩ := mem_sdiff.mp hy
  refine ⟨y,m.three _ hq,m.low _ hq,m.triangle hq,ys,m.sub hq,
    fun eq => out (mem_insert.mpr (.inl eq)),?_,all,fun _ => m.sees hq⟩
  intro edge
  have cl : CliqueOn G (insert y (four T q)) := by
    apply extend_clique (m.clique _ hq)
    intro v hv
    rcases mem_insert.mp hv with rfl | k
    · exact edge
    exact all _ k
  exact m.critical.no_high_five (insert_subset ys (m.four_sub hq))
    (by rw [card_insert_of_notMem out,m.size_four hq]) cl
    (mem_insert_of_mem (mem_insert_self ..)) (mem_filter.mp (m.high hq)).2.ge

end Data
end BK9.V3.Inactive
