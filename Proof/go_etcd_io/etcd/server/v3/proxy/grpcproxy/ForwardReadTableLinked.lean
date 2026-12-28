/- A proxy address usable before any machine has a local heap. Only
   ordinary Range requests are offered to the distributed client. Go
   still registers the full KV descriptor on the serving machine. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardContractsLinked
public import Proof.go_etcd_io.etcd.client.v3.KVServiceV

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client Net
open go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors}

section global
variable [G : GooseGlobalGS .hasLC GF]
local instance proxyInv : InvGS_gen .hasLC GF := G.gooseInvGS

/-- The Range projection of the forwarding contract needs only the cluster
names. The service can refuse a request on either hop. -/
def proxyReadSpec (γ : KVNames) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ m Φ Ψe => iprop(⌜m.base.serializable = false⌝ ∗ ⌜opSizeOk (proxyRange m)⌝ ∗
    (□ ∀ d, Ψe d) ∗ □ ▷ ∀ md, etcdRangeSpecV γ md (rangeWireOf (proxyRange m)) Φ (fun _ => iprop(True)))

def proxyReadSvc (γ : KVNames) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.KV/Range" then
    some (.unary ⟨rangeReqWire, rangeRespWire, proxyReadSpec γ, false⟩)
  else none

variable [HasExt netExt] [π : NetProtoGS]

def proxyAddrAt (addr : GoString) (γ : KVNames) : IProp GF :=
  iprop(∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) addr (proxyReadSvc γ))

instance proxyAddrAt_persistent (addr : GoString) (γ : KVNames) :
    Persistent (proxyAddrAt (GF := GF) addr γ) := by
  unfold proxyAddrAt
  infer_instance

theorem proxyAddr_set (E : CoPset) (addr : GoString) (γ : KVNames) :
    ⊢ regCtx (Gg := G) -∗ addrUnset (Gg := G) addr ={E}=∗ proxyAddrAt (GF := GF) addr γ := by
  iintro #Hr Hu
  imod depSlots_alloc (Gg := G) E with ⟨%σ, #Hs⟩
  imod grpc_addr_set (Gg := G) (σ := σ) E addr (proxyReadSvc γ) $$ Hr Hs Hu with #Ha
  imodintro
  unfold proxyAddrAt
  iexists σ
  iexact Ha

end global

variable [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

theorem proxyAddr_range [HasExt netExt] [NetProtoGS] (addr : GoString) (γ : KVNames) :
    proxyAddrAt (GF := GF) addr γ ⊢
      isGrpcRpcsMd (Req := pbRangeRequest) (Rep := pbRangeResponse) [addr]
        go!"/etcdserverpb.KV/Range" (proxyReadSpec γ) := by
  unfold proxyAddrAt
  iintro ⟨%σ, #Ha⟩
  ihave Hr := isGrpcRpcMd_of_addr (Req := pbRangeRequest) (Rep := pbRangeResponse) (σ := σ)
    addr go!"/etcdserverpb.KV/Range" (proxyReadSvc γ) (proxyReadSpec γ) false
    (by unfold proxyReadSvc; rw [ite_eq_left rfl]; rfl) $$ Ha
  iExactEq Hr; rfl

variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- Give the wire entry its implementation at this machine's freshly
allocated proxy. The client need never learn the two local pointers. -/
theorem proxyReadServes (p api : Loc) (members : List GoString) (γ : KVNames) (wl : Option KVWl) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    serviceCalls p (routes api members (memberView (GF := GF) γ wl)) ⊢
    grpcServes (proxyReadSvc γ) [] [] (kvRegs p) [rangeStreamReg p] := by
  iintro ⟨#Hp, Hcalls⟩
  ihave #Hr := runs p (routes api members (memberView (GF := GF) γ wl)) $$ [$Hp $Hcalls]
  iunfold kvMethods at Hr
  icases BigSepL.bigSepL_cons.1 $$ Hr with ⟨#Hrange, -⟩
  unfold grpcServes
  iintro !> %name %ent %he
  unfold proxyReadSvc at he
  split at he
  · subst name
    cases he
    simp only [grpcServesEnt, grpcServesEntOf]
    isplitr
    · ipureintro; simp [rangeStreamReg]
    iintro %mh %srv %hm
    rw [← methods_regs p (routes api members (memberView (GF := GF) γ wl))] at hm
    simp [kvMethods] at hm
    obtain ⟨rfl, rfl⟩ := hm
    iexists pbRangeRequestT, pbRangeResponseT, proxyReadSpec γ, false
    isplitr
    · ipureintro; exact ⟨pbRangeRequestT_ok, pbRangeResponseT_ok, rfl⟩
    iExactEq Hrange; rfl
  · contradiction

end Perennial.EtcdGrove.grpcproxy
