/- Proxy construction keeps the supplied KV client and the new cache.
The returned completion channel is already closed. -/
module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Perennial.Golang.Theory.Chan

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)
open go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache (DefaultMaxEntries NewCache)
open go_etcd_io.etcd.client.v3 (Client)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

def proxyFields (sv : GoInterfaceOk) (kv cache : GoInterfaceOk) : IProp GF :=
  iprop(∃ p : Loc, ⌜sv = ⟨go.GoType.PointerType kvProxy.ty, #p⟩ ∧ p ≠ null⌝ ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok kv ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache)

abbrev NewKvProxy.spec : Prop :=
  ∀ (c : Loc) (kv : GoInterfaceOk) (n : w64) (P : IProp GF) (Q : GoInterfaceOk → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    c.[Client, go!"KV"] ↦□ GoInterface.ok kv ∗ globalAddr DefaultMaxEntries ↦□ n ∗ P ∗
    ({{ P }} (App (Val (@! NewCache)) (Val #n))
      {{ (cache : GoInterfaceOk), RET #(GoInterface.ok cache); Q cache }}) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.proxy.grpcproxy.NewKvProxy)) (Val #c))
  {{ (sv : GoInterfaceOk) (donec : Loc), RET (PairV #(GoInterface.ok sv) #donec);
    (∃ cache, proxyFields sv kv cache ∗ Q cache) ∗
    ∃ γ, isChan donec γ Unit ∗ ownChan γ Unit (.Closed []) }}

end Perennial.EtcdGrove.grpcproxy
