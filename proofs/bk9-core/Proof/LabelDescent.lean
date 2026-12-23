import OreTerminal

/-! # Protected labels survive terminal reduction away from the two tips -/

namespace BK9.V3
open Finset SimpleGraph LowTriangle
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T Q : Finset V} {P : Finset (Finset V)} {x y v : V}
    [DecidableRel (reduced G S T x y).Adj]
    (d : LowTriangle G S T x y) (h : CriticalOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5)

namespace LowTriangle
include d h cap

theorem reduced_high : HighAt (reduced G S T x y) (insert x (LowTriangle.rest S T x y)) v ↔
    v ∈ LowTriangle.rest S T x y ∧ HighAt G S v := by
  obtain ⟨_,_,_,_,low,keep⟩ := d.degrees h (cap _ d.hx) (cap _ d.hy)
  constructor
  · rintro ⟨hv,dv⟩
    have mem := (mem_insert.mp hv).resolve_left (fun eq => by rw [eq,low] at dv; contradiction)
    exact ⟨mem,(mem_sdiff.mp mem).1,(keep _ mem).trans dv⟩
  · rintro ⟨hv,_,dv⟩
    exact ⟨mem_insert_of_mem hv,(keep _ hv).symm.trans dv⟩

omit cap [DecidableRel (reduced G S T x y).Adj] in
theorem reduced_four (sub : Q ⊆ LowTriangle.rest S T x y) (cl : CliqueOn G Q) :
    CliqueOn (reduced G S T x y) Q :=
  fun _ hu _ hv ne => ((d.reverse_join h).interior _ (sub hu) _ (sub hv)).mpr (cl _ hu _ hv ne)

theorem covered_reduce (cov : SquareCovered G S) :
    SquareCovered (reduced G S T x y) (insert x (LowTriangle.rest S T x y)) := by
  intro a b u v sq
  obtain ⟨ma,ha⟩ := (d.reduced_high h cap).mp sq.ha
  obtain ⟨mb,hb⟩ := (d.reduced_high h cap).mp sq.hb
  obtain ⟨mu,hu⟩ := (d.reduced_high h cap).mp sq.hx
  obtain ⟨mv,hv⟩ := (d.reduced_high h cap).mp sq.hy
  have j := d.reverse_join h
  obtain ⟨Q,sub,size,cl,meet⟩ := cov a b u v
    ⟨ha,hb,hu,hv,sq.ab,sq.xy,mt (j.interior _ ma _ mb).mpr sq.missing₁,
      mt (j.interior _ mu _ mv).mpr sq.missing₂,
      (j.interior _ ma _ mu).mp sq.ax,(j.interior _ ma _ mv).mp sq.ay,
      (j.interior _ mb _ mu).mp sq.bx,(j.interior _ mb _ mv).mp sq.by'⟩
  have stay {w : V} (hw : w ∈ Q) := d.four_disjoint sub size cl (cap _ d.hx) (cap _ d.hy) hw
  have inc : Q ⊆ LowTriangle.rest S T x y := by
    rcases meet with m | m | m | m
    · exact stay m ma
    · exact stay m mb
    · exact stay m mu
    · exact stay m mv
  exact ⟨Q,inc.trans (subset_insert ..),size,d.reduced_four h inc cl,meet⟩

end LowTriangle

namespace HighLabels

def retained (P : Finset (Finset V)) (S T : Finset V) (x y : V) :=
  P.filter fun Q => Q ⊆ LowTriangle.rest S T x y

variable (lab : HighLabels G S P)
include lab d cap


end HighLabels
end BK9.V3
