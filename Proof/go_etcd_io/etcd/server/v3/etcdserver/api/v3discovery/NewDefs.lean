/-
What `newDiscovery` and `JoinCluster` take of their configuration and of the client they make of it. Lean-first
(discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.NewTotal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Contract
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.go_etcd_io.etcd.client.v3.InvClientConfig
public import Spec.go_etcd_io.etcd.client.v3.ClientLogLevel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [cl_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The discovery configuration `C` is one a client can be made of**: no TLS (`noTLSAt`), the credentials `au`, the plain
endpoints `eps` (whose text joined by commas, which is logged, is under 2^61 bytes), and what `clientv3.New` takes of the client configuration made of it, whose
tokens meet `P`. -/
def discCfgOk (C : DiscoveryConfig) (dqs dqa : DFrac) (au : go_etcd_io.etcd.client.v3.AuthConfig) (eps : List GoString)
    (P : GoString → IProp GF) : IProp GF :=
  iprop(noTLSAt C.ConfigSpec'.Secure' dqs ∗ authConfigAt C.ConfigSpec'.Auth' dqa au ∗ ⌜(go!",".intercalate eps).length < 2 ^ 61⌝ ∗
    clientCfgOkN (clientConfigOf C.ConfigSpec' au) eps ∗ clientAuthPre (clientConfigOf C.ConfigSpec' au) eps P)

/-- **The endpoints `eps` serve the KV `γ`** (persistent): a client that `New` makes of them is one of `γ` (`discCli`). -/
def discServes (eps : List GoString) (V : WEnv GF) (P : GoString → IProp GF) (γ : KVNames) (dup : Bool) : IProp GF :=
  iprop(□ ∀ cl : Loc, isNewClient cl eps V -∗ clientTokAt cl eps P ={⊤}=∗ discCli cl γ dup)

instance discServes_persistent (eps : List GoString) (V : WEnv GF) (P : GoString → IProp GF) (γ : KVNames) (dup : Bool) :
    Persistent (discServes eps V P γ dup) := by
  unfold discServes; infer_instance

/-- The client part of a discovery configuration, borrowed. -/
theorem dcfg_spec (dc : Loc) (dq : DFrac) (C : DiscoveryConfig) :
    dc ↦{dq} C ⊢ (structFieldRef DiscoveryConfig go!"ConfigSpec" dc ↦{dq} C.ConfigSpec' ∗
      (structFieldRef DiscoveryConfig go!"ConfigSpec" dc ↦{dq} C.ConfigSpec' -∗ dc ↦{dq} C) : IProp GF) := by
  iintro H
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ H
  ihave H := typedPointsto_split _ _ _ $$ H
  simp only [TypedPointsto.typedPointstoDef, named]
  icases H with ⟨H1, H2⟩
  iframe H1
  iintro H1
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef, named]
  iframe

/-- Its token and its endpoints, borrowed. -/
theorem dcfg_strs (dc : Loc) (dq : DFrac) (C : DiscoveryConfig) :
    dc ↦{dq} C ⊢ (structFieldRef DiscoveryConfig go!"Token" dc ↦{dq} C.Token' ∗
      structFieldRef go_etcd_io.etcd.client.v3.ConfigSpec go!"Endpoints" (structFieldRef DiscoveryConfig go!"ConfigSpec" dc) ↦{dq}
        C.ConfigSpec'.Endpoints' ∗
      (structFieldRef DiscoveryConfig go!"Token" dc ↦{dq} C.Token' -∗
        structFieldRef go_etcd_io.etcd.client.v3.ConfigSpec go!"Endpoints" (structFieldRef DiscoveryConfig go!"ConfigSpec" dc) ↦{dq}
          C.ConfigSpec'.Endpoints' -∗ dc ↦{dq} C) : IProp GF) := by
  iintro H
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ H
  ihave H := typedPointsto_split _ _ _ $$ H
  simp only [TypedPointsto.typedPointstoDef, named]
  icases H with ⟨Hs, Ht, -⟩
  ihave %Hnn2 := typedPointsto_not_null _ _ _ $$ Hs
  ihave Hs := typedPointsto_split _ _ _ $$ Hs
  simp only [TypedPointsto.typedPointstoDef, named]
  icases Hs with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, -⟩
  iframe H1 Ht
  iintro Ht H1
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef, named]
  iframe Ht
  iapply typedPointsto_combine _ _ _ Hnn2
  simp only [TypedPointsto.typedPointstoDef, named]
  iframe

/-- Its request timeout, borrowed. -/
theorem dcfg_tmo (dc : Loc) (dq : DFrac) (C : DiscoveryConfig) :
    dc ↦{dq} C ⊢ (discTmo dc ↦{dq} C.ConfigSpec'.RequestTimeout' ∗
      (discTmo dc ↦{dq} C.ConfigSpec'.RequestTimeout' -∗ dc ↦{dq} C) : IProp GF) := by
  iintro H
  icases dcfg_spec dc dq C $$ H with ⟨H, Hback⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ H
  ihave H := typedPointsto_split _ _ _ $$ H
  simp only [TypedPointsto.typedPointstoDef, named]
  icases H with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩
  unfold discTmo
  iframe H2
  iintro H2
  iapply Hback
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef, named]
  iframe

end defs

end v3discovery
end EtcdGrove
end Perennial
