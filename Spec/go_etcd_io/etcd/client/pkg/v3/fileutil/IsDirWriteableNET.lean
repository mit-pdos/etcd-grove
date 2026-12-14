/- Lean-first (no Rocq counterpart).
`fileutil.IsDirWriteable(dir)` with no error over a leftover `.touch` (2026-12-12, raftcrash's `walR.dirW.spec`,
ledger "dirW (D1)"): `IsDirWriteable.spec`'s pre (`.touch` holding nothing or a file, `WalFs.tmpEnt`: a crash between
the probe's create and its remove leaves the file) where the file system does not fail (`FsNoErr`) and `dir/.touch`
fits: `nil`, `.touch` holding nothing again, no other name changed. A leftover file is truncated by the probe's
`os.WriteFile` (`O_WRONLY|O_CREATE|O_TRUNC`: `os.WriteFile.specTruncSNE`), not an error; an absent one is created
(`IsDirWriteable.specNE`'s path); the unlink cannot fail. Proved in
`Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/IsDirWriteable.lean` (`wp_proofNET`).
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
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specNET : Prop :=
  ∀ (dir : GoString) (R : Roots) (J : Ino) (dq : DFrac) (N : NameSet) (q r qc : Qp) (hJ : NamesH)
    (Ld : NamesH → IProp GF),
  dir.length < 2 ^ 60 → N.Mem go!".touch" → q + r = 1 → FsNoErr → PathFits (child dir go!".touch") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
      osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R dir dq J ∗ osCallPerm (GF := GF) (callKey R dir) qc ∗
      osNames (GF := GF) J N (DFrac.own q) hJ ∗ Ld hJ ∗ osNamesLend J N r (touchOk J) Ld ∗
      WalFs.tmpEnt (hJ.cur !! go!".touch") }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
  {{ RET #interface.nil; osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
      ∃ hJ', osNames J N (DFrac.own q) hJ' ∗ Ld hJ' ∗
        ⌜hJ'.cur !! go!".touch" = none ∧ ∀ b, b ≠ go!".touch" → hJ'.cur !! b = hJ.cur !! b⌝ }}

end spec

end EtcdGrove
end Perennial
