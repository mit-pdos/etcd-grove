/-
`os.OpenFile(d/b, flag, perm)` with `O_CREATE` of a name `b` holding a **directory**, under a claim on any names `N`
containing `b` at any fraction: it fails, and changes nothing. Go: `os.OpenFile` is `open(2)` (retried on `EINTR`), and
Linux's `open(2)` refuses `O_CREAT` (or any write access) on a directory with `EISDIR` (open(2): "pathname refers to a
directory and the access requested involved writing (that is, `O_WRONLY` or `O_RDWR` is set)"); the file extension's
`Open` step only fails there (`OpenEffect` opens a directory read-only without `O_CREAT`/`O_TRUNC`;
`Fs.openCreateDirStep`, `Proof/os/OpenCreateDirN.lean`). For `os.WriteFile.specDirN` (`fileutil.IsDirWriteable`'s probe
`dir/.touch` where `.touch` is a directory: what a restart's `TouchDirAll` reports as an error). Proved in
`Proof/os/OpenFileDirN.lean`, over `Fs.wp_osOpenCreateSN_dir`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.os.PkgInit
public import Spec.os.OpenFileS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.OpenFile.specCreateDirN : Prop :=
  ∀ (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j J : Ino) (N : NameSet) (dq dqn : DFrac) (h : NamesH)
    (qc : Qp),
  OpenFlagsOk (flag ||| W64 0x80000).toNat → (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1 →
  perm &&& W32 0o600 = W32 0o600 → NameOk b → N.Mem b → h.cur !! b = some (.dir J) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N dqn h }}
    (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); ⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOk err ∗
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j N dqn h }}

end spec

end EtcdGrove
end Perennial
