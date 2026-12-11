/-
**`fileutil.TouchDirAll(lg, d)` of an existing directory `d` whose `.touch` is a directory: an error, nothing changed**
(FU/ = `client/pkg/fileutil/fileutil.go` at the pin). Go: `TouchDirAll`'s walk before the probe (`Exist`,
`CheckDirPermission`, the parent's `syncDir`; or the climb, `MkdirAll`, the `syncDir`s) writes no name of `d`, and the
probe `IsDirWriteable(d)` (FU/fileutil.go:36-45) fails: its `os.WriteFile(d/.touch)` opens `.touch` with `O_CREATE` for
writing, which Linux refuses with `EISDIR` (`IsDirWriteable.specDir`), and `TouchDirAll` returns that error
(FU/fileutil.go:84). What `bootstrap`'s restart arm (`server/etcdserver/bootstrap.go:64, :68`) does with a data or member
directory a crash left that way: `TouchDirAll` reports it and `bootstrap` returns the error. The caller holds the claim
`(J, N)`, `.touch ∈ N`, at any fraction `q`; it comes back unchanged (the spine and call permission are kept by the
walk's callees and not returned). Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/TouchDirAllTouchDir.lean`, over
`fileutil.TouchDirAll.wp_dirG` (`TouchDirAllGen.lean`). Lean-first.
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
abbrev fileutil.TouchDirAll.specTouchDir : Prop :=
  ∀ (lg : Loc) (R : Roots) (d : GoString) (J J' : Ino) (dq : DFrac) (qc : Qp) (N : NameSet) (q : Qp) (h : NamesH),
  d.length < 2 ^ 60 → N.Mem go!".touch" → h.cur !! go!".touch" = some (.dir J') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      zapLoggerOk (GF := GF) lg ∗ osInv ∗ osSharedInv R ∗ osAboveInv ∗
      osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗ osNames J N (DFrac.own q) h }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #d))
  {{ (err : GoInterface), RET #err; ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗ osNames J N (DFrac.own q) h }}

end spec

end EtcdGrove
end Perennial
