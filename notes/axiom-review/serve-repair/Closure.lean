import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness
open Lean
/-- every constant reached from `r` through types and bodies, with its parent -/
partial def walk (env : Environment) (r : Name) : Std.HashMap Name Name := Id.run do
  let mut seen : Std.HashMap Name Name := {}
  seen := seen.insert r r
  let mut todo := #[r]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    let some c := env.find? n | continue
    let mut ds := c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := false) then ds := ds ++ v.getUsedConstants
    if let .inductInfo i := c then ds := ds ++ i.ctors.toArray
    for d in ds do
      unless seen.contains d do
        seen := seen.insert d n
        todo := todo.push d
  return seen
run_cmd do
  let env ← getEnv
  for r in [`Perennial.EtcdGrove.etcd_dist.etcd_robust.spec, `Perennial.EtcdGrove.etcd_dist.etcd_robust_nocrash.spec, `Perennial.EtcdGrove.k8s_dist.k8s_robust.spec] do
    unless env.contains r do logInfo m!"no {r}"; continue
    let s := walk env r
    logInfo m!"{r}: {s.size} constants"
    for t in [`Perennial.go_uber_org.zap.Config.Build.impl, `Perennial.net.ListenConfig.Listen.impl, `Perennial.Net.ReadStep, `Perennial.Net.ExpiredOk, `Perennial.net.http.Server.Serve.impl, `Perennial.net.http.Serve.impl, `Perennial.EtcdGrove.grpcServeTokLis, `Perennial.EtcdGrove.lisServe] do
      if s.contains t then
        let mut p := [t]; let mut x := t
        for _ in List.range 60 do
          let y := s.getD x x
          if y == x then break
          x := y; p := x :: p
        logInfo m!"  YES {t}: {p}"
      else logInfo m!"  no {t} (exists: {env.contains t})"
