import Quartic.SixPath
namespace Quartic.Six.Rows
open Finset B1 Neon
variable {V : Type} [DecidableEq V] {g : V → V → Prop} {p x z a b i j k l : V}
  {r : Six.Rows g p} {h : UnitId V → Fin 3} {q : UnitId V → UnitId V → Fin 3}
  {u : V → Fin 3} {t : V → V → Fin 3}

theorem endsFar (e : r.Gap i j) (d : r.Dart i k) (f : r.Dart j l) (o : r.Inside k l) :
    r.U i ≠ r.U j := by
  intro w
  rcases r.inU w with s|s
  · exact Quartic.sep r.v.s (r.edge o.mem)
      (r.outer_unique e.rev.reg (r.outer_change d.outer s) f.outer)
  exact e.2.2.2.2 (r.opp e.rev.reg s).2.1

theorem Path.result [Fintype V] (s : r.Path x z a b h q u t) : Free g 6 := by
  let edge (i j : V) := H (q (r.U i) (r.U j))
  suffices r.Rules s.board.dye edge (fun i => s.board.dye i p) from this.finish
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun {_} _ => rfl,?_,?_,?_⟩
  · intro i j d e
    by_cases f : r.C j = r.D i
    · exact s.board.sym ⟨r.regOf d f,f⟩
    have o : r.Pin i j := ⟨⟨d,f⟩,e⟩
    rw [s.shared o,s.shared o.flip]; simp only [or_comm]
  · exact fun {_ _ _} d => s.board.inj (s.ends.reg (r.np d)) d
  · exact fun {_ _ _ _} d e l => s.board.diag (s.ends.reg (r.np l)) d e l
  · exact fun {_ _ _} l d => s.outside d l
  · intro i j _; unfold edge; rw [s.sw.sym]
  · intro i j k _ _
    exact hueMiss _ _ _ _ _ (s.sw.avoid _ _).symm _
  · intro i j k l _ _ d f
    right; unfold edge; rw [d.eq,f.eq]
  · intro i k l j e d f o
    right
    rw [s.centers o d.center f.center]
    have m := r.link e.rev.reg o.rev.1 f.outer
    rw [← o.eq] at m
    exact congrArg H (s.sw.via (endsFar e d f o) (r.link e.reg o.1 d.outer) m)
  · intro i k l j _ d f _
    exact ((f.fork d.center).2 (s.ends.reg (r.np f.1))).elim
  · exact fun {_ _} d f => s.atVertex d f
  · exact fun {_ _} d => (s.ends.noWeak d).elim
  exact fun {_ _ _} d => (s.ends.noWeak d).elim

theorem endpointLocal [Fintype V] (e : r.Ends x z) (d : r.U x ≠ r.U z)
    (n : ¬r.Adj (r.U x) (r.U z)) : Free g 6 := by
  obtain ⟨a,b,j,k,l⟩ := endPlan e.first d e.last n
  obtain ⟨h,q,s,w⟩ := endSwatch e.first d
  obtain ⟨u,t,f⟩ := r.labels
  exact (show r.Path x z a b h q u t from ⟨e,d,j,k,l,s,w,f⟩).result

omit [DecidableEq V] in
theorem endpoint [Fintype V] (av : Avoidable g) (i : r.End x) : Free g 6 := by
  classical
  obtain ⟨z,j,d⟩ := r.anotherEnd i
  have e : r.Ends x z := ⟨i,j,d⟩
  exact endpointLocal e (e.apart av) (e.separate av)

end Quartic.Six.Rows

