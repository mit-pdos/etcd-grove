/-
`concurrency.stm.Get(keys...)` (`client/v3/concurrency/stm.go`). Lean-first (no Rocq counterpart); see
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

/-- `s.Get(keys...)` (a `*stm`: `RepeatableReads`, `ReadCommitted`), keys under `pfx`: a written
key's value, or `fetch`'s (`GetPost`), for a call that fits (`STMCallOk`). A client error aborts it
(`stmRet`). -/
abbrev stm.Get.spec : Prop :=
  ∀ (V : EtcdView GF) (b : Loc) (pfx : GoString) (st : STMSt) (gs : List (OpFull → OpFull)) (ksl : GoSlice)
    (ks : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗ (stmEnv V pfx b ∗ stmRsetOwn pfx b st.reads ∗ stmWsetOwn pfx b st.writes ∗
      stmOptsOwn b gs ∗ ⌜ReadOptsOk gs⌝ ∗ ksl ↦*□ ks ∗ ⌜∀ k ∈ ks, pfx <+: k⌝ ∗
      ⌜STMCallOk st ks []⌝) }}
    (App (Val (b @!! go.GoType.PointerType stm.ty @!! go!"Get")) (Val #ksl))
  {{ (r : val), RET r; levelTok 0 ∗ (stmRet r fun v : GoString => iprop(
      ∃ reads' : GMap GoString ReadM, stmRsetOwn pfx b reads' ∗
      stmWsetOwn pfx b st.writes ∗ stmOptsOwn b gs ∗
      ⌜GetPost ks st v { reads := reads', writes := st.writes, n := st.n + ks.length }⌝)) }}

end spec

end concurrency
end EtcdGrove
end Perennial
