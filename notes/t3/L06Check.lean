/- L06 check for #92 (zeldovich-4, track t3). Run with `lake env lean --run notes/t3/L06Check.lean` after building RealRowsLinked.
Outside the library; nothing imports it. It checks, on the constants the X04 assembly's proofs reach
(the values of `X04.touch`, `X04.hyps`, and the realization `dataU.touchMember_holds`, transitively):
* `bootFs.touchMember.law` (= `bootFsTouchMember.spec`, row L06) is not reached: the member directory's
  `TouchDirAll` of etcd_robust is row D54 (`dataU.touchMember_holds`), not the server Link's law;
* the file-system facts that call rests on: the proved `fileutil.TouchDirAll.spec` (no `ReadDir`, so not
  the 1,024-entry chunk behavior of L02/L11), and the store invariant's `FsNoErr ∧ DirFits dd`
  (`dataStoreInvU`), made once at the store's allocation (`dataAllocU_core`'s premises), not `FsInit`'s
  names (`NamesFit`, L12);
* the axioms `X04.touch` rests on. -/
import Lean

open Lean Meta Elab Command

namespace L06Check

/-- Every constant reachable from `roots` through types and values (theorems included). -/
partial def reachE (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      let cs := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      for c in cs do
        unless seen.contains c do todo := c :: todo
  return seen

def touchRoot : Name := `Perennial.EtcdGrove.etcd_dist.Skel.X04.touch
def hypsRoot : Name := `Perennial.EtcdGrove.etcd_dist.Skel.X04.hyps

def watched : List Name :=
  [ `Perennial.EtcdGrove.bootFs.touchMember.law,
    `Perennial.EtcdGrove.bootFsTouchMember.spec,
    `Perennial.EtcdGrove.bootFs.memberDir,
    `Perennial.EtcdGrove.bootFs.touchData.law,
    `Perennial.EtcdGrove.bootstrapBackend.metaSnap.law,
    `Perennial.EtcdGrove.fileutil.TouchDirAll.spec,
    `Perennial.EtcdGrove.etcd_dist.Skel.dataU.touchMember_holds,
    `Perennial.EtcdGrove.walfs.fileutil.wp_TouchDirAll, `Perennial.EtcdGrove.fileutil.TouchDirAll.wp_proof,
    `Perennial.EtcdGrove.etcd_dist.Skel.dataAllocU_core, `Perennial.EtcdGrove.etcd_dist.Skel.dataStoreInvU,
    `Perennial.Fs.FsNoErr, `Perennial.Fs.DirFits, `Perennial.Fs.FsInit, `Perennial.Fs.NamesFit,
    `Perennial.EtcdGrove.os.ReadDir.spec, `Perennial.EtcdGrove.os.File.ReadDir.spec, `Perennial.EtcdGrove.fileutil.ReadDir.spec,
    `Perennial.EtcdGrove.os.RemoveAll.specSubSNE ]

def run (env : Environment) : IO Unit := do
  for r in [touchRoot, hypsRoot] do
    unless env.contains r do throw (IO.userError s!"missing root {r}")
    let s := reachE env [r]
    IO.println s!"{r}: {s.size} constants reached"
    for w in watched do
      let st := if env.contains w then (if s.contains w then "REACHED" else "not reached") else "(no such constant)"
      IO.println s!"  {w}: {st}"
    let axs := s.toList.filter fun n => match env.find? n with
      | some (.axiomInfo _) => true | _ => false
    IO.println s!"  axioms reached ({axs.length}): {axs}"

end L06Check

def main (_ : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked }] {}
  L06Check.run env
  return 0
