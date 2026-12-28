/-
**snap's names-only functions and methods over `opaque` bodies** (etcd-grove#94 N4, 2026-12-15;
coordinator-E's batch plan 7742304004 and option (a) 7742572960). Each function the proofs call but goose
does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/snap.toml`): its body is an `opaque X.impl`
(`TrustedCode/go_etcd_io/etcd/server/v3/etcdserver/api/snap.lean`), the same in every semantics instance,
to which the package's `Assumptions` pin the entry (`FuncUnfold`, `MethodUnfold (ptr Snapshotter)`).
`X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is
`X.implSpec X.impl` (same binders as the old axiom), and `X.wp_proof : X.spec` (the files `<X>.lean`) is a
theorem from it, taking snap's `Assumptions`. Witnesses: `ImplOkWitness.lean` (`NewMessage`,
`ReleaseSnapDBs`, `SaveDBFrom`). `DBFilePath` was here until 2026-12-22 (#102 item 12): proved over its body.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.NewMessage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__ReleaseSnapDBs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter__SaveDBFrom
public import GeneratedProof.io.fs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI snap go_etcd_io.raft.v3

section newMessage
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- `snap.NewMessage.spec` of the body `impl` in place of the table entry (etcd-grove#94 N4). -/
abbrev snap.NewMessage.implSpec (impl : val) : Prop :=
  ∀ (ml : Loc) (st : MsgSt) (rc : GoInterface) (sz : w64),
  {{ msgOwn (GF := GF) ml DFrac.discard st ∗ msgSzC False ml st ∗ io.rcCloseOk rc ∗
      ⌜0 ≤ sint.Z sz ∧ sint.Z sz < 2 ^ 62⌝ }}
    (App (App (App (Val impl) (Val #ml)) (Val #rc)) (Val #sz))
  {{ (m : Loc), RET #m;
      msgIs m ml rc ∗ ∃ (tsz : w64) (c : Loc) (γc : ChanNames),
        structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message
          go!"TotalSize" m ↦□ tsz ∗
        msgCloseC m c ∗ isChanBag γc c (V := Bool) (fun _ => iprop(True)) }}

include sem in
/-- The trust boundary of `snap.NewMessage` (until etcd-grove#94 N4 the axiom `snap.NewMessage.wp_proof`,
over the table entry); see `NewMessage.lean`'s docstring and the spec's
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/NewMessage.lean`). -/
axiom snap.NewMessage.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions] [_root_.Perennial.errors.Assumptions]
    [_root_.Perennial.go_etcd_io.raft.v3.Assumptions] :
  snap.NewMessage.implSpec (GF := GF) (hG := hG)
    _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.NewMessage.impl

end newMessage

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `snap.Snapshotter.ReleaseSnapDBs.spec` of the body `impl` in place of the table entry
(etcd-grove#94 N4). -/
abbrev snap.Snapshotter.ReleaseSnapDBs.implSpec (impl : val) : Prop :=
  ∀ (ss sn mp : Loc) (sd : GoString) (dq dq' : DFrac) (md : SnapshotMetadataM) (γd γh : GName) (q : Qp)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter ss sd ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗
      snapDirInvG sd γd γh img Rm ∗ snapDirShare γh q ∗
      □ (∀ j : w64, ⌜uint.Z j < uint.Z md.Index'⌝ -∗ Rm j) }}
    (App (App (Val impl) (Val #ss)) (Val #sn))
  {{ (err : GoInterface), RET #err;
      sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOpt mp dq' md ∗ snapDirShare γh q ∗
      ⌜err = GoInterface.nil ∨ ¬ dirReadOk ss⌝ }}

include sem in
/-- The trust boundary of `snap.Snapshotter.ReleaseSnapDBs` (until etcd-grove#94 N4 the axiom
`snap.Snapshotter.ReleaseSnapDBs.wp_proof`, over the table entry); see the spec's docstring
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Snapshotter__ReleaseSnapDBs.lean`). -/
axiom snap.Snapshotter.ReleaseSnapDBs.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions] :
  snap.Snapshotter.ReleaseSnapDBs.implSpec (GF := GF) (hG := hG)
    _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ReleaseSnapDBs.impl

/-- `snap.Snapshotter.SaveDBFrom.spec` of the body `impl` in place of the table entry (etcd-grove#94 N4). -/
abbrev snap.Snapshotter.SaveDBFrom.implSpec (impl : val) : Prop :=
  ∀ (ss : Loc) (sd : GoString) (rd : GoInterface) (Src : List w8 → IProp GF) (Pre Φ : List w8 → Prop)
    (e : GoInterface) (r0 : List w8) (id : w64) (D : backend.Data) (γd γh : GName) (q : Qp)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (T : Nat),
  (∀ t, Φ (r0 ++ t) → backend.boltImage t D ∧ backend.boltImageLe t T) →
  {{ isSnapshotter (GF := GF) ss sd ∗ snapDirInvG sd γd γh img Rm ∗ snapDirShare γh q ∗
      http.streamReaderOk rd Src Pre Φ e ∗ http.ioEOF e ∗ Src r0 ∗ □ img id D ∗ ⧖ T ∗
      ⌜http.copyReadsOnly (GF := GF) rd⌝ }}
    (App (App (App (Val impl) (Val #ss)) (Val #rd)) (Val #id))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err); http.errStrOk err ∗ snapDirShare γh q ∗
      ∃ t : List w8, Src (r0 ++ t) ∗
        (⌜err = GoInterface.nil⌝ -∗ ⌜Φ (r0 ++ t) ∧ 0 ≤ sint.Z n⌝ ∗ snapSaved γd id) }}

include sem in
/-- The trust boundary of `snap.Snapshotter.SaveDBFrom` (until etcd-grove#94 N4 the axiom
`snap.Snapshotter.SaveDBFrom.wp_proof`, over the table entry); see `Snapshotter__SaveDBFrom.lean`'s
docstring and the spec's. -/
axiom snap.Snapshotter.SaveDBFrom.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions] [_root_.Perennial.errors.Assumptions] :
  snap.Snapshotter.SaveDBFrom.implSpec (GF := GF) (hG := hG)
    _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.SaveDBFrom.impl

end rest

end EtcdGrove
end Perennial
