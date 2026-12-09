/-
(hNS H7, N4 T4 rev. 4 (G3), 2026-12-09, coordinator-E #84 7549709927; ledger "hNS H7 N4 T4 rev. 4") **`fileutil.Exist`
of the backend's name at a first start** (`bootstrap.go:256`), on a fraction `q` of a claim `N` on the name's directory
holding the name's last component `b`, which names no directory: `Exist` gives the claim back, and its `false` means
the name holds nothing. The first start's `bootstrapBackend` arm: there code holds half of the snapshot directory's
claim (the slot's data row holds the other), not the whole claim `existFree.law`/`existHolds.law` take. Proved
(`Proof/.../etcdserver/bootstrapBackendExistHalf.lean`, as `existNamed`). Not a Go function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The claim `existHalf` takes and gives back: the name `p = d/b`, the directory side of the path, a share of its call
permission, and the fraction `q` of the claim `N ∋ b` of the directory `j` at the history `h`, whose `b` is no
directory. (hNS H7 step 10, 2026-12-09) The directory `j` is a parameter, not under `∃`: the caller keeps knowing which
directory's claim it gets back (step 10 hands it to the open's update, beside the slot's half of the same claim). -/
def bootstrapBackend.existHalfPre (p : GoString) (N : Fs.NameSet) (j : Fs.Ino) (q : Qp) (h : Fs.NamesH) : IProp GF :=
  backend.onFs iprop(∃ (R : Fs.Roots) (d b : GoString) (dq : DFrac) (qc : Qp),
    ⌜p = Fs.child d b ∧ NameOk b ∧ N.Mem b ∧ Fs.PathFits p ∧ ∀ J, h.cur !! b ≠ some (.dir J)⌝ ∗
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R d dq j ∗ Fs.osCallPerm (Fs.callKey R d) qc ∗
    Fs.osNames j N (DFrac.own q) h)

/-- See the file header: `Exist(p)` at code's fraction `q` of a claim holding the name's last component; `false`
only if the name holds nothing (at any split `d/b` of `p` with `b` a name: §11.3's text had no `NameOk b`, without
which a split whose `b` holds a `/` would make the post false). -/
abbrev bootstrapBackend.existHalf.law : Prop :=
  ∀ (p : GoString) (N : Fs.NameSet) (j : Fs.Ino) (q : Qp) (h : Fs.NamesH),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre p N j q h }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #p))
  {{ (x : Bool), RET #x; bootstrapBackend.existHalfPre p N j q h ∗
      ⌜x = false → ∀ (d b : GoString), p = Fs.child d b → NameOk b → h.cur !! b = none⌝ }}

/-- **`bootstrapBackend.existHalf.law`**, named for the server's link. -/
abbrev bootstrapBackendExistHalf.spec : Prop := bootstrapBackend.existHalf.law (GF := GF)

end spec

end EtcdGrove
end Perennial
