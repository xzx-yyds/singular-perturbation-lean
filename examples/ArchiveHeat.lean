import SingularPerturbation.Archive.Engines


theorem constant_initial_heat (t x : ℝ) (ht : 0 < t) :
    deriv (fun s => DiplomEngine.heatSolution (fun _ => 3) s x) t =
      deriv (deriv (fun z => DiplomEngine.heatSolution (fun _ => 3) t z)) x :=
  DiplomEngine.heatSolution_heat_equation (fun _ => 3) continuous_const 3
    (fun _ => by norm_num) t x ht

