/-
`os.WriteFile(d/b, data, perm)` of a name `b` holding a **directory**, under a claim on any names `N` containing `b` at
any fraction: it fails, and changes nothing. Go (`os/file.go`, `WriteFile`): `OpenFile(name, O_WRONLY|O_CREATE|O_TRUNC,
perm)`, and its error is returned before any write; the open fails with `EISDIR` (`os.OpenFile.specCreateDirN`,
`Spec/os/OpenFileDirN.lean`). For `fileutil.IsDirWriteable.specDir`. Proved in `Proof/os/WriteFileDirN.lean`.
Lean-first.
-/
module

public import Spec.os.OpenFileDirN
public import Spec.os.WriteFile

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
abbrev os.WriteFile.specDirN : Prop :=
  ∀ (d b : GoString) (sl : GoSlice) (dqs : DFrac) (bs : List w8) (perm : w32) (R : Roots) (j J : Ino) (N : NameSet)
    (dq dqn : DFrac) (h : NamesH) (qc : Qp),
  NameOk b → N.Mem b → h.cur !! b = some (.dir J) → perm &&& W32 0o600 = W32 0o600 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N dqn h ∗ sl ↦*{dqs} bs }}
    (App (App (App (Val (@! os.WriteFile)) (Val #(child d b))) (Val #sl)) (Val #perm))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ osPathS R d dq j ∗
      osCallPerm (callKey R d) qc ∗ osNames j N dqn h ∗ sl ↦*{dqs} bs }}

end spec

end EtcdGrove
end Perennial
