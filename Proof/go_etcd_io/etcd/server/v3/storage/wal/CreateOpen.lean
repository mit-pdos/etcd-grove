/- Lean-first (no Rocq counterpart).
# `wal.Create`'s two open cases (#85 A6.1, coordinator-E #85 7591800106 and 7594781039)

`wal.Create.spec`'s `free` branch (the name free in the area: `Exist(dir)` answered `false`) witnesses
every error by the file system failing (`¬ FsNoErr`), except at two calls, whose callee specs cannot carry
that witness while the trusted `os` model over-approximates Go:

* `os.RemoveAll(dir.tmp)` (`wal.go:139`): the model of `removeAllFrom` (`models/os/model.go:782-859`,
  `Code/os.lean`'s `modelRemoveAllFrom`) ends a pass of `Readdirnames` chunks by `gomodel.Choose()`, so it can
  `rmdir` a directory it has not emptied and return `ENOTEMPTY` with no failing step; Go
  (`os/removeall_at.go:137,150`, go1.27.3) stops only after a pass whose read reached EOF.
* `fileutil.CreateDirAll(dir.tmp)` (`wal.go:143`): its `TouchDirAll` checks the directory with
  `IsDirWriteable`, whose `WriteFile(dir/.touch, "")` writes nothing; the model's empty `Write`
  (`models/os/model.go:340-346`) returns any errno with no extension step, where Linux returns `(0, nil)`
  (`examples/osfs/semantics/model_os_writefile.go`, `TestEmptyWrite`, measured).

Each is named here as a **law**: the callee's spec with the failure witness the model fix will let it
carry (a spec gap from the trusted model, not an etcd bug). `Create`'s `free` branch error arm carries
`¬ FsNoErr ∨ ¬ rmTmpLaw ∨ ¬ cdaLaw`: no sorry and no axiom; a client that needs a no-error `Create`
(`wal.Create.specSrv`) takes the two laws as hypotheses, open until the trusted-model packet lands (then
`os.RemoveAll.specSubS` and `fileutil.CreateDirAll.spec` carry the witness, and each law is that spec).
-/
module

public import Spec.os.RemoveAll
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalFs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- **Open case 1** (`wal.go:139`, see the file header): `os.RemoveAll.specSubS` with the failure witness
`err ≠ nil → ¬ FsNoErr ∨ ¬ PathFits (child d b)`. True of Go, not of the trusted model. -/
abbrev wal.Create.rmTmpLaw : Prop :=
  ∀ (d b : GoString) (j : Ino) (R : Roots) (qd : Qp) (h : NamesH) (cl : List Claim),
  NameOk b → SubCover cl (h.cur !! b) → ClRanked cl →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osNames j (.only [b]) (DFrac.own 1) h ∗ osClaimsW cl ∗ osCallPerm (callKey R d) 1 }}
    (App (Val (@! os.RemoveAll)) (Val #(child d b)))
  {{ (err : GoInterface), RET #err; osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) 1 ∗
      (∃ (h' : NamesH) (cl' : List Claim), osNames j (.only [b]) (DFrac.own 1) h' ∗ osClaimsW cl' ∗
        ⌜EntsSub h'.cur h.cur ∧ ClsSub cl' cl ∧
          (err = interface.nil → FsNoErrAt (child d b) → FsNoErrAt d → h'.cur !! b = none)⌝) ∗
      fmtErrorOkOrNil err ∗
      ⌜err ≠ interface.nil → ¬ FsNoErr ∨ ¬ PathFits (child d b)⌝ }}

end laws

section laws2
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Open case 2** (`wal.go:143`, see the file header): `fileutil.CreateDirAll.spec` with the failure
witness `¬ FsNoErr ∨ ¬ PathFits (child d ".touch")` on its error arm. True of Go, not of the trusted
model. -/
abbrev wal.Create.cdaLaw : Prop :=
  ∀ (lg : Loc) (R : Roots) (jp : Ino) (d parent name : GoString) (qp : Qp) (h : NamesH),
  d = child parent name → NameOk name → d.length < 2 ^ 60 → h.cur !! name = none →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗ osPathS R parent (DFrac.own qp) jp ∗
      osCallPerm (callKey R parent) 1 ∗ osNames jp (.only [name]) (DFrac.own 1) h }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.CreateDirAll)) (Val #lg)) (Val #d))
  {{ (err : GoInterface), RET #err; osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
      ((⌜err ≠ interface.nil ∧ (¬ FsNoErr ∨ ¬ PathFits (child d go!".touch"))⌝ ∗ ∃ h', tmpDirH jp name h') ∨
        (⌜err = interface.nil⌝ ∗ ∃ (h' hJ : NamesH) (J : Ino) (n : Nat),
          ⌜h'.cur !! name = some (.dir J) ∧ h'.next ≤ n ∧ hJ.cur = ∅⌝ ∗
          osNames jp (.only [name]) (DFrac.own 1) h' ∗ osNames J (.except []) (DFrac.own 1) hJ ∗
          osCommitLb n)) }}

end laws2

end EtcdGrove
end Perennial
