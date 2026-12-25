/-
`clientv3.NewKVFromKVClient(remote, c)` (`client/v3/`; the in-process client of `v3client.New`, real start-up P9). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCtxClient

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `NewKVFromKVClient(remote, c)` of any stub `remote` and a client `c`: a new `*kv` over `remote` with the
client's call options (`kvOver`), as a `KV`. Nothing is asked of the stub: the constructor only stores it. Scope:
`c` is not nil (Go allows a nil client, whose call options are then nil; `v3client.New` passes its own). -/
abbrev NewKVFromKVClient.spec : Prop :=
  ∀ (remote : GoInterface) (c : Loc) (sl : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ ⌜c ≠ null⌝ ∗ clientF c go!"callOpts" ↦□ sl }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.NewKVFromKVClient)) (Val #remote)) (Val #c))
  {{ (v : GoInterface), RET #v; ∃ p : Loc,
      ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #p⌝ ∗ kvOver p remote sl }}

end spec

end EtcdGrove
end Perennial
