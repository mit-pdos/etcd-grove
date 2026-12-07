/-
`s.ApplyLeasePrimary(member)` (`apply.LeasePrimaryApplier`): the claim of the entry being applied
(`ConsistentApplyingIndex`) persisted in the backend under the batch transaction, `leaseClaimLatest`
set, and the lessor promoted (own claim) or demoted.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.ApplyLeasePrimary(member)`**, the apply thread (`isServer`, its view of the server, which holds the
claim fields), at the consistent index's applying pair `(a, t)` (`ciApplying`, whose `a` is the entry's
index), with the wake-up channel (`srvLeaseConfInv`), a reader slot of `bemu` (`s.Backend()`) and the
thread's token (the lessor's `Promote`): it returns them. No admitted entry reaches it yet (`apply.rqOk`
admits no `LeasePrimary` request, ledger 2026-12-06); its backend write is the KV model's (the claim
record in the meta bucket, which the backend's model does not have: the proof's one `sorry`). -/
abbrev EtcdServer.ApplyLeasePrimary.spec : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (a t member : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServer s γ ci TM E ρ γr ∗ srvLeaseConfInv s ∗ ciApplying ci a t ∗
      srvBemuReaderAt s E.γbe E.γlv ∗ threadTok }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ApplyLeasePrimary")) (Val #member))
  {{ RET #(); ciApplying ci a t ∗ srvBemuReaderAt s E.γbe E.γlv ∗ threadTok }}

end spec

end EtcdGrove
end Perennial
