import SingularPerturbation
import Lean.Util.CollectAxioms

open Lean Elab Command

-- 包内所有常量（含投影、私有和自动生成声明），不将依赖包的常量计入数量。
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut found : NameSet := {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`SingularPerturbation).isPrefixOf m do continue
    count := count + 1
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do throwError "{name}: unexpected axiom {ax}"
      found := found.insert ax
  if count == 0 then throwError "no package constants"
  logInfo m!"{count} package constants; axiom union: {found.toArray}"
