/-
`os.Rename(oldpath, newpath)` of a file whose old name goes to the caller at the commit (2026-12-28): `os.Rename.spec`
(`Spec/os/Rename.lean`) with the update `renStepG` in place of `renStep`, so its post does not say that code holds the
name `src` free. For a caller whose old name may be written by another call before this one returns
(`storage.OpenSnapshotBackend`: the snapshot directory's `<i>.snap.db`). Proved in `Proof/os/RenameGive.lean`.
-/
module

public import Spec.os.Rename
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStepGive

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev os.Rename.specGive : Prop :=
  ∀ (src dst : GoString) (F : Fs.Ino → IProp GF) (γ : VDB) (c1 c2 : Qp) (s1 s2 : Option Qp) (J : Fs.Ino)
    (Qr : Fs.Ino → IProp GF),
  parentOf src = parentOf dst → src ≠ dst → fracRest c1 s1 → fracRest c2 s2 →
  {{ fileAtQ (GF := GF) src c1 F ∗ bPathQ γ dst c2 J ∗ renStepG src dst γ c1 s1 s2 J F Qr }}
    (App (App (Val (@! _root_.Perennial.os.Rename)) (Val #src)) (Val #dst))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ ∃ is : Fs.Ino, fileAtI dst c2 is J Qr ∗
      renamed src dst }}

end spec

end EtcdGrove
end Perennial
