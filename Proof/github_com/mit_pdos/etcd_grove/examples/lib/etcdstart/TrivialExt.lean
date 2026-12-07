/- Lean-first (no Rocq counterpart).

# The examples' extensions (2026-10-26; since 2026-11-02 the request ids' issue record)

Perennial's semantics runs a program against a closed list of GooseLang extensions (Perennial
`4ce1bd4da`, `GooseLang/Ext.lean`), which replaced the single FFI. The examples use no extension
operation: their proofs are generic over the list (`[GooseExts] [GooseSemantics] [GooseInterp]`),
and their closed theorems (`examples/*/Adequacy.lean`) close it as `[trivialExt]`, an extension
with no operations, no values and no state, whose ghost state is trivial. (Before, they closed it
with the disk FFI, whose operations they did not use either; Perennial removed it, `7b607280f`.)

Since the restart plan's R2c stage 2 (2026-11-02) the closure, still named `trivialExts` (the
examples' adequacy files use the names), is `[idIssueExt]`: the request ids' issue record
(`GooseLang/Ext/IdIssue`), the model-only state the trusted `idutil` `Generator.Next` steps through.
Its only operation is that model's; a program that never runs it sees GooseLang's semantics alone,
as with `trivialExt`, which stays defined here, unused.

Since 2026-11-15 (`wal-lean`, the user's decision (A)) the etcd and Kubernetes examples, whose
initialization runs `fileutil`'s (an `F_OFD_GETLK` probe over the Linux file extension), close it as
`FsExts.lean`'s `etcdFsExts` (`[idIssueExt, fsExt]`) instead; the raft, mvcc and lintest examples keep
this one.
-/
module

public import Perennial.GooseLang.Ext.Reflect.Specs
public import Perennial.GooseLang.Ext.Clock.Specs
public import Perennial.GooseLang.Adequacy
public import GooseLang.Ext.IdIssue.Specs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The extension with no operations, no values and no state. -/
@[reducible] def trivialExt : GooseExt where
  name := "github.com/mit-pdos/etcd-grove/examples/lib/etcdstart.trivialExt"
  Val := Empty
  LocalState := Unit
  GlobalState := Unit

/-- It never steps (it has no operation) and survives a crash unchanged. -/
instance trivial_semantics : ExtSemantics trivialExt where
  step _ _ _ _ _ _ _ _ _ _ := False
  crash _ _ := True

/-- Its ghost state: none. -/
instance trivial_interp : ExtInterp trivialExt where
  LocalGS _ := Unit
  GlobalGS _ := Unit
  localCtx _ _ := iprop(True)
  globalCtx _ _ := iprop(True)
  PreG _ := Unit
  initgP _ := True
  initP _ _ := True
  globalStart _ _ := iprop(True)
  localStart _ _ := iprop(True)
  global_init _ _ _ _ := by
    iapply bupd_intro; iexists (); isplitl [] <;> itrivial
  local_init _ _ _ _ _ := by
    iapply bupd_intro; iexists (); isplitl [] <;> itrivial

/-- **The examples' extensions: the request ids' issue record alone** (since 2026-11-02, the restart
plan's R2c stage 2; until then `trivialExt`). The record (`GooseLang/Ext/IdIssue`) is what the
trusted model of `idutil`'s `Generator.Next` steps through; a program that never calls it sees
GooseLang's semantics, as with `trivialExt`. The names stay (`trivialExts`, ...), so that the
examples' closures need not change but for the extension's ghost state (`goosePreGExts`: the
universal camera, `IdIssueGpreS`) and its `HasExt` (`trivialExts_hasExt`). Last, Go's reflection (`reflectExt`, stateless: it steps only on
`internal/reflectcore`'s primitive calls), as for every Go program. -/
@[reducible] def trivialExts : GooseExts := ⟨[idIssueExt, reflectExt, clockExt]⟩

attribute [local instance] trivialExts

@[reducible] def trivialExtsSemantics : GooseSemantics := ⟨(idIssue_semantics, reflect_semantics, clock_semantics, ⟨⟩)⟩

@[reducible] def trivialExtsInterp : GooseInterp := ⟨(idIssue_interp, reflect_interp, clock_interp, ⟨⟩)⟩

attribute [local instance] trivialExtsSemantics trivialExtsInterp

/-- The examples' programs have the issue record (by computation; a local instance of a closed
theorem). -/
theorem trivialExts_hasExt : HasExt idIssueExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

/-- The programs have Go's reflection extension (`reflectExt`, stateless: it steps only on
`internal/reflectcore`'s primitive calls; by computation). -/
theorem trivialExts_hasReflect : HasExt reflectExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

/-- The programs have the clock extension (`clockExt`, Perennial's: the machines' monotonic
clocks, which `time.now` reads; by computation). -/
theorem trivialExts_hasClock : HasExt clockExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

end EtcdGrove
end Perennial
