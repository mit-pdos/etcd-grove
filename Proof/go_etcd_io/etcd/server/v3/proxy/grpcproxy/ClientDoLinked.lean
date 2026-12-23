/- Supply the proxy's KV.Do premise from the concrete client. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.Base
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.KVDoPlain
public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode client
open go_etcd_io.etcd.client.v3 (Op OpResponse)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The same KV interface read by NewKvProxy points at a client of the
registered members. The endpoint registrations supply the workload contract. -/
theorem isNewClient_isKvW [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (eps : List GoString) (V : WEnv GF)
    (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    isNewClient cl eps V ∗ ([∗list] a ∈ eps, kvRegsVW a γ wl) ∗ kvDupNR dup eps ⊢
      ∃ api : Loc, clientF cl go!"KV" ↦□ GoInterface.ok (kvIfaceOf api) ∗
        isKvW api γ wl dup := by
  iintro ⟨#Hcl, #Hregs, #Hdup⟩
  ihave ⟨%api, #Hfield, #Hobj⟩ := isNewClient_kv cl eps V $$ Hcl
  iexists api
  iframe Hfield
  unfold isKvW
  iexists eps
  iframe Hobj Hregs Hdup

/-- Resources for one outbound call. For a write these are supplied after
cache invalidation and Size. For a read they are supplied on entry, and R
can pass the successful reply to the cache or return a client error. -/
def clientDoPre (γ : KVNames) (wl : Option KVWl) (dup : Bool) (o : OpFull)
    (Q : KVState → IProp GF) (R : OpResponse → GoInterface → IProp GF) : IProp GF :=
  iprop(levelTok 0 ∗ doRunOk γ wl dup o Q ∗ ⌜opSizeOk o⌝ ∗
    ∀ (r : OpResponse) (err : GoInterface), levelTok 0 -∗
      doOut o (putStOk γ (putWireOf o) Q) (rangeStOk γ (rangeWireOf o) Q)
        (delStOk (deleteWireOf o) Q) r err -∗ R r err)

/-- The concrete interface call required by writeCalls and rangeCalls.
The response still carries the client's field ownership and state facts. -/
abbrev clientDoSpec : Prop :=
  ∀ (api : Loc) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (o : OpFull)
    (Q : KVState → IProp GF) (R : OpResponse → GoInterface → IProp GF),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      isKvW api γ wl dup ∗ ctxOk ci cd ∗ ctxErrClient ci cd ⊢
    ∀ op : Op,
      {{ clientDoPre γ wl dup o Q R ∗ opFullAt op o }}
        (App (App (Val #(methods (kvIfaceOf api).ty go!"Do" (kvIfaceOf api).v))
          (Val #(GoInterface.ok ci))) (Val #op))
      {{ (r : OpResponse) (err : GoInterface), RET (PairV #r #err); R r err }}

theorem clientDo_of_specP (wp_Do : kv.Do.specP (GF := GF)) :
    clientDoSpec (GF := GF) := by
  intro api γ wl dup ci cd o Q R
  iintro ⟨#Hpkg, #Hkv, #Hctx, #Hce⟩ %op !> %Φ ⟨Hpre, Hop⟩ HΦ
  iunfold clientDoPre at Hpre
  icases Hpre with ⟨Hlt, Hrun, %hsz, Hpost⟩
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  iapply (wp_Do api γ wl dup ci cd op o Q) $$ [Hlt Hrun Hop]
  · iframe Hclient Hlt Hkv Hctx Hce Hop Hrun
    ipureintro; exact hsz
  inext
  iintro %r %err ⟨Hlt, -, Hout⟩
  iapply HΦ
  iapply Hpost $$ %r %err Hlt Hout

/-- Link the proxy call to the client implementation and its retry RPCs. -/
theorem clientDo [go_etcd_io.etcd.client.v3.Assumptions]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : clientDoSpec (GF := GF) :=
  clientDo_of_specP (kv.Do.specP_of client.v3.kv.wp_Do)

end Perennial.EtcdGrove.grpcproxy
