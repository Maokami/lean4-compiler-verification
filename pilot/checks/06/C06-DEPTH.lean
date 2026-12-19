import Chapter06
namespace CheckC06Depth

example {ρ : Chapter02.Env} {i : Chapter06.Instr} {s t : Chapter06.Stack}
    (h : Chapter06.step ρ i s = .ok t) :
    (t.length : Int) = s.length + Chapter06.effect i :=
  step_length h
example {ρ : Chapter02.Env} {p : List Chapter06.Instr} {s t : Chapter06.Stack}
    (h : Chapter06.run ρ p s = .ok t) :
    (t.length : Int) = s.length + Chapter06.netEffect p :=
  run_length h

end CheckC06Depth

#print axioms step_length
#print axioms run_length
