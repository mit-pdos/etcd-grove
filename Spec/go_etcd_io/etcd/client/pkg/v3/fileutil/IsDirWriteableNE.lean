/- Lean-first (no Rocq counterpart).

`fileutil.IsDirWriteable(dir)` with no error (2026-12-11, for `fileutil.CreateDirAll.specNE`):
`IsDirWriteable.spec` for a `.touch` holding nothing, where the file system does not fail (`FsNoErr`) and
`dir/.touch` fits: `nil`, `.touch` holding nothing again, no other name changed. The probe's create
(`os.WriteFile.specEmptySncNNE`, whose empty `Write` is the hypothesis `os.File.Write.specEmptyNE`, #92
7629824180) and its unlink (`os.Remove.specFileSncNFmt`'s witness) cannot fail. Proved in
`Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/IsDirWriteable.lean` (`wp_proofNE`).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable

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
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specNE : Prop :=
  ∀ (dir : GoString) (R : Roots) (J : Ino) (dq : DFrac) (N : NameSet) (q r qc : Qp) (hJ : NamesH)
    (Ld : NamesH → IProp GF),
  dir.length < 2 ^ 60 → N.Mem go!".touch" → q + r = 1 → hJ.cur !! go!".touch" = none →
  FsNoErr → PathFits (child dir go!".touch") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
      osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R dir dq J ∗ osCallPerm (GF := GF) (callKey R dir) qc ∗
      osNames (GF := GF) J N (DFrac.own q) hJ ∗ Ld hJ ∗ osNamesLend J N r (touchOk J) Ld }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
  {{ RET #interface.nil; osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
      ∃ hJ', osNames J N (DFrac.own q) hJ' ∗ Ld hJ' ∗
        ⌜hJ'.cur !! go!".touch" = none ∧ ∀ b, b ≠ go!".touch" → hJ'.cur !! b = hJ.cur !! b⌝ }}

end spec

end EtcdGrove
end Perennial
