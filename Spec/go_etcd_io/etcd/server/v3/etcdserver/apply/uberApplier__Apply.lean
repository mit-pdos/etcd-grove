/-
`apply.uberApplier.Apply` (uber_applier.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/InvUber.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantRest

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`a.Apply(r, shouldApplyV3)`**: the current applier's `Apply` with `dispatch`: the auth
layer's admin rejection (the state as it is), or `dispatch`'s outcome (`applyStep`, from the state
`x`). The wrapper's `SkipRangeExecution` is set only for a transaction (`apply.Apply` sets it so).
The backend's tokens lent (`kvOwnPre`, strict M1, 2026-11-05). The certificates
of the logs the request may commit (`certPre`; 2026-10-14, unit T1). A compaction admitted with
its facts (`cmpAdmit`), the apply thread's compaction resources at `x.crev` before and at `x'.crev`
after (`applyStep`'s clause; M2's apply side, 2026-10-31: items 4, 11). The rest state's premise
`restReqOk`, `dispatch`'s (the cluster-rows stage, 2026-11-02). A grant (the lease-grant stage,
2026-11-03) as `dispatch`'s: admitted at `rqOk E.lg`, with its permits, the half of the live set
`T` and the rest buckets after it (`grantIdsA`, `grantRestA`), its answer (`grantResA`; a revocation's, `opAnsRA`, the lease-expiry plan's X6), its
outcome the lessor's verdict at `T` (`grantOutOkA`; amendment (C), 2026-11-03), the ids the lessor
ever had `U` with an applied grant's id added (`everOwn`, `grantFresh`: the lease-expiry plan's E3
(c), 2026-11-05). (The lease-expiry plan's S2–S4, Q-S6 (A-ii), 2026-11-05) The
record's TTL `t` at least the grant's request (`grantTTLOk`). (Auth-lease S4 item 7b, 2026-11-17)
In a cluster that grants leases, the lessor window's target for the request (`winTgt`), asked only with `v3`
(without it nothing reaches the backend). (T10 step 2) Its no-lock outcome changed nothing the server's
models track, including the lease-primary claim (`applyNoEff`). (Lease timing S5 stage B, ledger 2026-12-07) `dispatch`'s claim half and lease-primary
resource (`claimHalf`, `lrOwn`), the claim unchanged by the admin rejection (no `LeasePrimary` request needs admin
permission, `leasePrimaryKindOk`). (S5c of the promise ghost, ledger 2026-12-10 pg19) `dispatch`'s claim evidence
(`lpEv`). -/
abbrev apply.uberApplier.Apply.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : ApplierOptions) (x : apply.ApplyKV) (r : Loc)
    (rq : IRRModel) (skip v3 cc : Bool) (F : mvcc.Log) (Pre Q Post : IProp GF) (rs : apply.RestM)
    (T U : List w64) (cl : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.uberIs E Ch p opts ∗
      apply.irrWrapperFullIs r rq skip ∗ apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPreO cc v3 E Ch x.chain rq x.log T (fun _ => True) rs Pre Q Post cl apply.bkRd ∗
      apply.certPreV v3 E x.chain rq x.log ∗
      ⌜apply.rqOk E.lm x.log rq ∧ apply.dispatchOk E.authOn rq ∧
        (v3 = true → apply.cmpAdmit x.log rq) ∧ apply.dispatchModeOk E.authMode cl rq v3⌝ ∗
      ⌜(E.lg = true → v3 = true → apply.winTgt E.win rq x.log T) ∧ (E.lg = false → E.win = none)⌝ ∗
      □ (⌜v3 = true⌝ → apply.cmpPermRq E rq) ∗ □ (⌜v3 = true⌝ → apply.grantPermRq E rq) ∗
      apply.ltHalf E T ∗ apply.everOwn E U ∗ □ (⌜v3 = true⌝ → apply.grantFresh E rq U) ∗
      apply.revokeOwn E rq ∗
      ⌜skip = true → rq.txn.isSome = true⌝ ∗ srvApi.kvLogLb E.γs F ∗ apply.applyTok E ∗
      E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ ⌜apply.restReqOk v3 rq rs ∧ apply.restAlarmOk rq v3 rs⌝ ∗ ⌜apply.ccOk cc v3 E rq⌝ ∗ E.RO rs ∗
      apply.cmpOwn E x.crev Ch.loan ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 Post ∗ apply.grantEv E x.chain rq cl T v3 }}
    (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"Apply")) (Val #r)) (Val #v3))
  {{ (ar : Loc), RET #ar; apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗ ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut),
      apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗
      apply.cPost v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq v3 x x' T rs out) ∗
      apply.ltHalf E (apply.revokeIdsA rq v3 out (apply.grantIdsA rq v3 out T)) ∗
      apply.everOwn E (apply.grantIdsA rq v3 out U) ∗ apply.revokeOwn E rq ∗
      (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
          ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq v3 o t⌝ ∗ E.RO (apply.revokeRestA T rq v3 out
        (apply.grantRestA t rq v3 out (apply.restOut rq v3 out rs)))) ∗
      ⌜apply.grantOutOkA x.chain rq v3 T out⌝ ∗ apply.cmpOwn E x'.crev Ch.loan ∗
      ⌜apply.applyStepCl cl rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o skip) ∧
        (∀ o sk, out = .dispatched o sk → apply.chainAfterAt rq v3 rs x.chain x'.chain) ∧
        apply.applyFloorOk rq v3 F x.log out⌝ ∗
      apply.resTrace ar ∗ apply.grantResA E rq out ar ∗ apply.opAnsRA E rq T rs out ar ∗
      apply.applyResultIs rq v3 x.log ar out ∗
      apply.applyAuthRes E.authMode x.chain rq v3 out }}

end spec

end EtcdGrove
end Perennial
