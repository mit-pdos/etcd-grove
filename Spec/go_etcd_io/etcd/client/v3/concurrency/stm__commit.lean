/-
`concurrency.stm.commit()` (`client/v3/concurrency/stm.go`). Lean-first (no Rocq counterpart); see
`InvSTM.lean`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTM

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- `s.commit()` (a `*stm`; any level's conflicts closure), knowing etcd has reached `lo`: the
transaction `If(conflicts...).Then(puts...)`, with the caller's update of the step it makes
(`stmStep`); nil if it failed, with `Pre` back, otherwise its response, with `stmOutcome`. A client error aborts it (`stmRet`). The attempt is within its sizes and the client's view's leases (`STMStOk`, so
that the transaction fits a gRPC message, `stmCommit_size`). -/
abbrev stm.commit.spec : Prop :=
  ∀ (V : EtcdView GF) (lvl : w64) (b : Loc) (pfx : GoString) (st : STMSt) (lo : w64)
    (Pre : IProp GF) (Post : w64 → List EtcdKv → List EtcdKv → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗ (stmEnv V pfx b ∗ stmRsetOwn pfx b st.reads ∗ stmWsetOwn pfx b st.writes ∗
      stmConflictsAt lvl pfx b ∗ etcdReached lo ∗ ⌜STMStOk V.lease st⌝ ∗
      Pre ∗ etcdUpdate V Pre (stmStep pfx lvl lo st) Post) }}
    (App (Val (b @!! go.GoType.PointerType stm.ty @!! go!"commit")) (Val #()))
  {{ (r : val), RET r; levelTok 0 ∗ (stmRet r fun resp : Loc => iprop(
      stmRsetOwn pfx b st.reads ∗ stmWsetOwn pfx b st.writes ∗
      (⌜resp = null⌝ ∗ Pre ∨ ⌜resp ≠ null⌝ ∗ stmOutcome pfx lvl lo st Pre Post resp))) }}

end spec

end concurrency
end EtcdGrove
end Perennial
