/-
`fileutil.IsDirWriteable(dir)` (fileutil.go:36-45) where `dir/.touch` is a **directory**: it fails, and changes nothing.
Go: `os.WriteFile(filepath.Abs(filepath.Join(dir, ".touch")), "", 0600)` opens `.touch` with `O_WRONLY|O_CREATE|O_TRUNC`,
which Linux refuses on a directory (`EISDIR`, `os.WriteFile.specDirN`); `IsDirWriteable` returns that error before its
`os.Remove`. The caller holds the claim `(J, N)`, `.touch ∈ N`, at any fraction; it comes back unchanged. For
`fileutil.TouchDirAll.specTouchDir` (a restart's `TouchDirAll` of a directory whose `.touch` a crash, or anything else,
left as a directory). Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/IsDirWriteableDir.lean`. Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.os.SharedAu
public import Spec.os.OpenFileTruncS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specDir : Prop :=
  ∀ (dir : GoString) (R : Roots) (J J' : Ino) (dq : DFrac) (N : NameSet) (dqn : DFrac) (qc : Qp) (hJ : NamesH),
  dir.length < 2 ^ 60 → N.Mem go!".touch" → hJ.cur !! go!".touch" = some (.dir J') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
      osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R dir dq J ∗ osCallPerm (GF := GF) (callKey R dir) qc ∗
      osNames (GF := GF) J N dqn hJ }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ osPathS R dir dq J ∗
      osCallPerm (callKey R dir) qc ∗ osNames J N dqn hJ }}

end spec

end EtcdGrove
end Perennial
