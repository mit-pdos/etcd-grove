/- Lean-first (no Rocq counterpart).

# The health workload of `examples/etcd/dist/client`: its vocabulary (#102 item 9)

`RunHealth` asks the members' health endpoints over HTTP and reads the store's revision over gRPC. What its checks
rest on, the cluster's KV names being `γk`:

- **The store's revision only grows** (`healthRevUpd γk`): a persistent read update of the KV whose result, at the
  state `σ` it fires at, is `healthEntry γk σ.rev`: every later state has at least that revision. It comes from the
  invariant that keeps the clients' half of the KV (`HealthRev.lean`). It is the
  result of `freshCheck`'s first read.
- **A member's client endpoint** (`healthRangeAt γk fl ep`): its table serves `Range` at the member's floor `fl`
  (`rangeEntF`): a caller that knows `fl n` reads no state older than a log of `n` entries. It is what bounds
  `freshCheck`'s second, serializable, read. A client of it alone is `healthClient`.
- **A member's health address** (`healthHttpAt γk g hep`): its HTTP protocol is `healthProto` over a request table
  `γt` and the member's floor `g`: a healthy answer of a quorum check to a request entered in the table with the
  revision `n` gives the floor `n + 1`; a check of the member's own state never answers `503`. The health workload runs
  with auth off only, hence the protocol's `false`.

`healthMember γk cl hep`: the client `cl` and the health address `hep` are of one member (one floor).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HealthProto
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist

/-- A list of pairs, as two lists in the same order. -/
theorem bigSepL2_map_both {PROP : Type _} [BI PROP] {A B C : Type _} (Φ : A → B → PROP) (f : C → A) (g : C → B)
    (l : List C) : ([∗list] x ∈ l, Φ (f x) (g x)) ⊢ [∗list] a;b ∈ l.map f;l.map g, Φ a b := by
  induction l with
  | nil => exact .rfl
  | cons x l ih =>
    exact BigSepL.bigSepL_cons.1.trans ((sep_mono .rfl ih).trans
      (BigSepL2.bigSepL2_cons (Φ := fun _ a b => Φ a b) (x1 := f x) (x2 := g x) (xs1 := l.map f) (xs2 := l.map g)).2)

section global
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The KV `γk`'s revision only grows** (persistent; see the file header). -/
def healthRevUpd (γk : KVNames) : IProp GF :=
  kvReadAu γk (fun σ => healthEntry γk σ.rev)

instance healthRevUpd_persistent (γk : KVNames) : Persistent (healthRevUpd (GF := GF) γk) := by
  unfold healthRevUpd; infer_instance

/-- **The endpoint `a` serves `Range` of the KV `γk` at the floor `fl`** (persistent; see the file header). -/
def healthRangeAt [π : NetProtoGS] (γk : KVNames) (fl : Nat → IProp GF) (a : GoString) : IProp GF :=
  iprop(∃ (σ : NetSlotGS) (Svc : GrpcSvc GF), grpcAddrAt (Gg := Gg) (π := π) (σ := σ) a Svc ∗
    ⌜Svc go!"/etcdserverpb.KV/Range" = some (rangeEntF γk fl)⌝)

instance healthRangeAt_persistent [π : NetProtoGS] (γk : KVNames) (fl : Nat → IProp GF) (a : GoString) :
    Persistent (healthRangeAt (GF := GF) γk fl a) := by
  unfold healthRangeAt; infer_instance

/-- **`hep` is the health address of a member of the KV `γk` with the floor `g`** (persistent; see the file header). -/
def healthHttpAt (γk : KVNames) (g : Option GName) (hep : GoString) : IProp GF :=
  iprop(⌜http.urlHostOk hep⌝ ∗ ∃ (fl : Bool) (γt : GName), healthTabAt γt γk ∗
    http.httpProtoAtG (Gg := Gg) hep (healthProto fl γt g))

instance healthHttpAt_persistent (γk : KVNames) (g : Option GName) (hep : GoString) :
    Persistent (healthHttpAt (GF := GF) γk g hep) := by
  unfold healthHttpAt; infer_instance

/-- **The member at the health address `hep` answers no `503` to a check of its own state**, but, if `st` (it may stop
gracefully), to one that reads the store (persistent). -/
def healthLocalAt (hep : GoString) (st : Bool) : IProp GF :=
  iprop(⌜http.urlHostOk hep⌝ ∗ ∃ (γt : GName) (g : Option GName),
    http.httpProtoAtG (Gg := Gg) hep (healthProto st γt g))

instance healthLocalAt_persistent (hep : GoString) (st : Bool) : Persistent (healthLocalAt (GF := GF) hep st) := by
  unfold healthLocalAt; infer_instance

/-- A health address's protocol asks nothing of a request. -/
theorem healthProto_req (au : Bool) (γt : GName) (g : Option GName) (R : http.HReq) (t : GName) :
    ⊢ (healthProto (GF := GF) au γt g).req R t := true_intro

/-- **What the start gives of one member** (persistent): its client endpoint, a valid address, and its health address,
at one floor. -/
def healthPeer [π : NetProtoGS] (γk : KVNames) (ep hep : GoString) : IProp GF :=
  iprop(⌜addrOk ep = true⌝ ∗ ∃ g : Option GName, healthRangeAt γk (kvFloorSeen g) ep ∗ healthHttpAt γk g hep)

instance healthPeer_persistent [π : NetProtoGS] (γk : KVNames) (ep hep : GoString) :
    Persistent (healthPeer (GF := GF) γk ep hep) := by
  unfold healthPeer; infer_instance

/-- The members' client endpoints are valid addresses. -/
theorem healthPeer_addrOk [π : NetProtoGS] (γk : KVNames) (eps heps : List GoString) :
    ([∗list] ep;hep ∈ eps;heps, healthPeer (GF := GF) γk ep hep) ⊢ ⌜∀ a ∈ eps, addrOk a = true⌝ := by
  induction eps generalizing heps with
  | nil => iintro -; ipureintro; simp
  | cons e eps ih =>
    iintro #H
    ihave %hl := BigSepL2.bigSepL2_length $$ H
    cases heps with
    | nil => simp at hl
    | cons h heps =>
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨#Hp, #H'⟩
    iunfold healthPeer at Hp
    icases Hp with ⟨%he, -⟩
    ihave %hr := ih heps $$ H'
    ipureintro
    exact List.forall_mem_cons.2 ⟨he, hr⟩

/-- **The health workload's share** (persistent): the members' client endpoints `eps` and health addresses `heps`, and
which may stop gracefully, `sts`, in the same order, over one KV whose revision only grows. -/
def healthShare [π : NetProtoGS] (eps heps : List GoString) (sts : List Bool) : IProp GF :=
  iprop(∃ γk : KVNames, healthRevUpd γk ∗ ([∗list] ep;hep ∈ eps;heps, healthPeer γk ep hep) ∗
    [∗list] hep;st ∈ heps;sts, healthLocalAt hep st)

instance healthShare_persistent [π : NetProtoGS] (eps heps : List GoString) (sts : List Bool) :
    Persistent (healthShare (GF := GF) eps heps sts) := by
  unfold healthShare; infer_instance

end global

section client
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`cl` is a client whose reads are of the KV `γk` at the floor `fl`** (persistent). -/
def healthClient (γk : KVNames) (fl : Nat → IProp GF) (cl : Loc) : IProp GF :=
  iprop(∃ (api : Loc) (addr : List GoString),
    clientF cl go!"KV" ↦□ interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
    kvObjAt api addr ∗
    isGrpcRpcsMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) addr go!"/etcdserverpb.KV/Range"
      (etcdRangeSpecVF γk fl))

instance healthClient_persistent (γk : KVNames) (fl : Nat → IProp GF) (cl : Loc) :
    Persistent (healthClient γk fl cl) := by
  have h : ∀ addr : List GoString, Persistent (isGrpcRpcsMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) addr
      go!"/etcdserverpb.KV/Range" (etcdRangeSpecVF γk fl)) := fun addr => isGrpcRpcsMd_persistent addr _ _
  unfold healthClient; infer_instance

/-- `newClient([ep])`'s client is one of the member at `ep`. -/
theorem healthClient_of_new [π : NetProtoGS] (γk : KVNames) (fl : Nat → IProp GF) (cl : Loc) (ep : GoString)
    (V : WEnv GF) :
    isNewClient cl [ep] V ∗ healthRangeAt (Gg := hG.goose_globalGS) γk fl ep ⊢ healthClient γk fl cl := by
  iintro ⟨#Hcl, #Hr⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, ⟨%api, #Hkvf, #Hobj⟩, -⟩
  iunfold healthRangeAt at Hr
  icases Hr with ⟨%σ, %Svc, #Ha, %h⟩
  iunfold healthClient
  iexists api, [ep]
  iframe Hkvf Hobj
  iapply (isGrpcRpcMd_mono (Req := pbRangeRequestU) (Rep := pbRangeResponse) ep go!"/etcdserverpb.KV/Range"
    (neverNoSpace (etcdRangeSpecVF γk fl)) (etcdRangeSpecVF γk fl) (etcdRangeSpecVF_never γk fl))
  iapply (isGrpcRpcMd_of_addr (Req := pbRangeRequestU) (Rep := pbRangeResponse) (σ := σ) ep
    go!"/etcdserverpb.KV/Range" Svc (neverNoSpace (etcdRangeSpecVF γk fl)) true h) $$ Ha

/-- **The client `cl` and the health address `hep` are of one member** (persistent). -/
def healthMember (γk : KVNames) (cl : Loc) (hep : GoString) : IProp GF :=
  iprop(∃ g : Option GName, healthClient γk (kvFloorSeen g) cl ∗
    healthHttpAt (Gg := hG.goose_globalGS) γk g hep)

instance healthMember_persistent (γk : KVNames) (cl : Loc) (hep : GoString) :
    Persistent (healthMember (GF := GF) γk cl hep) := by
  unfold healthMember; infer_instance

/-- **The workload's `*http.Transport` `tr`** (persistent): a round tripper of every network, of a process that uses no
HTTP proxy. -/
def healthTransport (tr : Loc) : IProp GF :=
  iprop(http.noProxyEnv (hG := hG) ∗ □ ∀ H : http.HttpNet GF,
    http.roundTripperOk H
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr))

instance healthTransport_persistent (tr : Loc) : Persistent (healthTransport (GF := GF) tr) := by
  unfold healthTransport; infer_instance

end client

end etcd_dist_client
end EtcdGrove
end Perennial
