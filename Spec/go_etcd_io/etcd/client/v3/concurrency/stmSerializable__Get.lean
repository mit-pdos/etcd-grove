/-
`concurrency.stmSerializable.Get(keys...)` (`client/v3/concurrency/stm.go`). Lean-first (no Rocq counterpart); see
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

/-- `s.Get(keys...)` (a `*stmSerializable`: the serializable levels), keys under `pfx`: `""` for no
key; a written key's value; otherwise the prefetched reads of `keys` move to the read set, and
`fetch`'s value; after the attempt's first read, the gets are at its header's revision
(`WithRev`) (`GetPost`), for a call that fits (`STMCallOk`). A client error aborts it (`stmRet`). -/
abbrev stmSerializable.Get.spec : Prop :=
  ∀ (V : EtcdView GF) (lvl : w64) (p : Loc) (pfx : GoString) (st : STMSt) (ksl : GoSlice) (ks : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗ (stmState V lvl pfx p st ∗ ksl ↦*□ ks ∗ ⌜isoSer lvl = true ∧ ∀ k ∈ ks, pfx <+: k⌝ ∗
      ⌜STMCallOk st ks []⌝) }}
    (App (Val (p @!! go.GoType.PointerType stmSerializable.ty @!! go!"Get")) (Val #ksl))
  {{ (r : val), RET r; levelTok 0 ∗ (stmRet r fun v : GoString => iprop(
      ∃ st' : STMSt, stmState V lvl pfx p st' ∗ ⌜GetPost ks st v st'⌝)) }}

end spec

end concurrency
end EtcdGrove
end Perennial
