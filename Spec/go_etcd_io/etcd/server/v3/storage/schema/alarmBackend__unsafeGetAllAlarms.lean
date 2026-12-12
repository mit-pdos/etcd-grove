/-
`(*alarmBackend).unsafeGetAllAlarms(tx)` (`server/storage/schema/alarm.go:91`). Lean-first (no Rocq
counterpart); for `GetAllAlarms` (prove-ps2-v3alarm, 2026-11-24).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMember
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmSet

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`ab.unsafeGetAllAlarms(tx)` over the held shared read transaction**, at a readers' state `rv` whose
alarm bucket is the image of the alarm set `Sb` (`rvBkt … = alarmBk Sb`, `Sb` without duplicates; the state
well formed, `rv.2.Wf`, as every held one is, `rtHeld_wf`): no error, and `ms` holding one owned
`*AlarmMember` per pair of `Sb`, in some order (`ds.Perm Sb`), each decoded from its key
(`alarmMemOwnC … (alarmMemOf x)`: member and type, no unknown fields). Go: `tx.UnsafeForEach(Alarm,
visitor)` walks the readers' entries of the bucket (`rtForEach`: exactly those of `rvBkt`), the visitor
`proto.Unmarshal`s each key into a fresh `AlarmMember` (the key is the encoding of its pair, so it decodes,
`alarmMemDecodeC_enc`) and appends it to `ms`. (#89 step 4, 2026-12-10; until then: the bucket empty, `ms`
nil.) -/
abbrev schema.alarmBackend.unsafeGetAllAlarms.spec : Prop :=
  ∀ (abl : Loc) (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (be rt rtx : Loc)
    (rv : backend.RView) (p : Qp) (Sb : AlarmSet),
  P.has mvcc.alarmBI → backend.rvBkt P rv go!"alarm" = alarmBk Sb → Sb.Nodup → rv.2.Wf →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend γ P W Pk be Pr ∗ backend.bF go!"readTx" be ↦□ rt ∗ backend.rtHeldF γ P be rtx rv p }}
    (App (Val (abl @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty @!! go!"unsafeGetAllAlarms"))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty)
        #rt : GoInterface)))
  {{ (ms : GoSlice) (err : GoInterface), RET (PairV #ms #err); ⌜err = GoInterface.nil⌝ ∗
      (∃ (ps : List Loc) (ds : AlarmSet), ms ↦* ps ∗
        ([∗list] l; x ∈ ps; ds, EtcdPb.alarmMemOwnC l (alarmMemOf x)) ∗ ⌜ds.Perm Sb⌝) ∗
      backend.rtHeldF γ P be rtx rv p }}

end spec

end EtcdGrove
end Perennial
