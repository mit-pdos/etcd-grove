/- Lean-first (no Rocq counterpart).

`fileutil.TouchDirAll(lg, d)` of an absent name with no error (2026-12-11, for `fileutil.CreateDirAll.specNE`):
`TouchDirAll.spec`'s `.absent` case (`d = parent/name`, `name` absent, the claim on `.only [name]`, the `mkdir`
and the probe lent by `osNamesLendMk`) where the file system does not fail (`FsNoErr`) and the probe
`d/.touch` fits (so `d` and `parent` do): `nil`, with the spec's success post. Under `FsNoErr`, `Exist(d)`
answers `false` and `Exist(parent)` `true` (so the one directory collected is `d`, and the one directory
synced is `parent`, `syncDir.specNE`), `MkdirAll` creates `name` (`os.MkdirAll.specSNE`), and the probe
succeeds (`IsDirWriteable.specNE`, whose empty `Write` is the hypothesis `os.File.Write.specEmptyNE`, #92
7629824180). Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/TouchDirAllAbsentNE.lean`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev fileutil.TouchDirAll.specAbsentNE : Prop :=
  ∀ (lg : Loc) (R : Roots) (jp : Ino) (d parent name : GoString) (qp q r : Qp) (h : NamesH)
    (Ld : NamesH → IProp GF) (LdJ : Ino → NamesH → IProp GF),
  d = child parent name → NameOk name → d.length < 2 ^ 60 → h.cur !! name = none → q + r = 1 →
  FsNoErr → PathFits (child d go!".touch") →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
      osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
      osNames jp (.only [name]) (DFrac.own q) h ∗ Ld h ∗ osNamesLendMk jp (.only [name]) r name Ld LdJ }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
  {{ RET #interface.nil; osPathS R parent (DFrac.own qp) jp ∗ osCallPerm (callKey R parent) 1 ∗
      ∃ (h' hJ : NamesH) (J : Ino) (n : Nat), osNames jp (.only [name]) (DFrac.own q) h' ∗ Ld h' ∗
        ⌜h'.cur !! name = some (.dir J) ∧ (∀ b, b ≠ name → h'.cur !! b = h.cur !! b) ∧ h'.next ≤ n ∧
          hJ.cur = ∅ ∧ ∀ xe ∈ hJ.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n⌝ ∗
        osNames J (.except []) (DFrac.own (1 : Qp).half) hJ ∗ LdJ J hJ ∗ osCommitLb n }}

end spec

end EtcdGrove
end Perennial
