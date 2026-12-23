/- Lean-first (no Rocq counterpart).

**The auth-on dist clients' shared facts** (#92 authd G0, 2026-12-10; `notes/p2-AO.md`): what every proof of an
`etcd_dist.authd.*_dist` contract over the client's generic specs (`kv.Put.specG`, ..., `authClient.*.spec`,
`lessor.*.spec`) takes from its client predicate and the view, so that the entry's `_D` direction
(`AuthOn*.lean`) applies at each attempt.

* **The attempts' tokens** (C1, `userTokAt`): `userClientAt`/`authClientAt`/`leaseUserAt` give the client's stub over
  a connection `conn` whose attempts carry a token the log binds to the principal, or the context's own
  (`attemptTokOk conn (authon.userTokP Γ.cl (principalOf cfg))`; `userClientAt_conn`, `authClientAt_conn`,
  `leaseUserAt_conn`).
* **The token fact at an attempt** (`tokAttV_of_attempt`): `attemptTokOk_elim` at the binding (timeless,
  `userTokP_timeless`), in any update whose mask holds the connection's namespace. A registration admits only a
  basic update (`isGrpcRpcMd_mono_upd`) and `attemptPre` is a plain wand, so the fact is taken where an update
  is: in a write's atomic update before it is opened (`aupd_post_stash_upd`, `kvAu1G_stash_upd`: the update's
  outer mask holds `grpcConnN`, `grpcConnN_kvAuM`), and in the reply's continuation, which the dist proofs state
  under `|={⊤}=>` and eliminate after the call.
* **The registrations** (`etcdSvc_on`, `isGrpcRpcMd_on_of_addr`): an auth-on view's table is `etcdSvcOn`'s, so each
  endpoint registers its member's entries.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnKVW
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnView
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.RefusedDist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

/-! ## An atomic update's commit, stashing what an update before it gives -/

/-- **`aupd_post_stash` with its persistent fact `P` obtained by an update at the outer mask** from a persistent
`Pre`: each time the update is opened, `h0` runs first (the opening is at `Eo`). -/
theorem aupd_post_stash_upd {PROP : Type _} [BI PROP] [BIAffine PROP] [BIFUpdate PROP] {TA TB : Std.Tele}
    {Eo Ei : CoPset} {α : TA.Arg → PROP} {β β' Φ Φ' : TA.Arg → TB.Arg → PROP} (Pre P : PROP)
    [Persistent Pre] [Persistent P] (h0 : Pre ⊢ |={Eo}=> P)
    (h : ∀ x y, P ∗ β' x y ⊢ β x y ∗ (Φ x y -∗ Φ' x y)) :
    Pre ∗ atomic_update Eo Ei α β Φ ⊢ atomic_update Eo Ei α β' Φ' := by
  change Pre ∗ atomic_update Eo Ei α β Φ ⊢ bi_greatest_fixpoint (atomic_update_pre Eo Ei α β' Φ') ()
  iintro ⟨#HPre, HAU⟩
  iapply greatest_fixpoint_coiter (atomic_update_pre Eo Ei α β' Φ')
    (fun _ => iprop(Pre ∗ atomic_update Eo Ei α β Φ)) $$ [] [HAU]
  · iintro !> %_ ⟨#HPre', H⟩
    unfold atomic_update_pre
    ihave Hacc := aupd_aacc $$ H
    unfold atomic_acc
    ihave HP0 := h0 $$ HPre'
    imod HP0 with #HP
    imod Hacc with ⟨%x, Hα, Hclose⟩
    imodintro
    iexists x
    iframe Hα
    isplit
    · icases Hclose with ⟨Hc, -⟩
      iintro Hα
      imod Hc $$ Hα with Hc
      imodintro
      ihave Hpair : iprop(Pre ∗ atomic_update Eo Ei α β Φ) $$ [Hc]
      · iframe HPre' Hc
      iexact Hpair
    · iintro %y Hβ
      icases Hclose with ⟨-, Hc⟩
      ihave Hb := h x y $$ [Hβ]
      · iframe HP Hβ
      icases Hb with ⟨Hb, HW⟩
      imod Hc $$ %y Hb with HΦ
      imodintro
      iapply HW $$ HΦ
  · iframe HPre HAU

section client
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`kvAu1G_stash` with its fact obtained by an update at the update's outer mask** (`aupd_post_stash_upd`). -/
theorem kvAu1G_stash_upd (γk : KVNames) (f : KVState → KVState) (G G' Q R : KVState → IProp GF)
    (Pre P : IProp GF) [Persistent Pre] [Persistent P] (h0 : Pre ⊢ |={(⊤ \ ↑srvRaftN) \ ↑kvN}=> P)
    (h : ∀ σ, P ∗ G' σ ⊢ G σ ∗ R σ) :
    Pre ∗ kvAu1G (GF := GF) γk f G Q ⊢ kvAu1G γk f G' (fun σ => iprop(Q σ ∗ R σ)) := by
  unfold kvAu1G
  refine aupd_post_stash_upd Pre P h0 (fun x y => ?_)
  rcases x with ⟨σ, ⟨⟩⟩
  simp only [Std.Tele.app]
  iintro ⟨#HP, Hk, Hr, HG⟩
  ihave Hg := h σ $$ [HG]
  · iframe HP HG
  icases Hg with ⟨Hg, HR⟩
  iframe Hk Hr Hg
  iintro HQ
  iframe HQ HR

/-- The connection's namespace is in a client update's outer mask (`kvAu1G`'s, `kvReadAu`'s). -/
theorem grpcConnN_kvAuM : (↑grpcConnN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvN := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
  exact ⟨⟨CoPset.mem_full, fun h => ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩⟩,
    fun h => ndot_ne_disjoint nroot (by decide) p ⟨hp, h⟩⟩

/-! ## The attempts' tokens -/

instance tokLogD_timeless (γl : GName) (t u : GoString) : Timeless (tokLogD (GF := GF) γl t u) := by
  unfold tokLogD; infer_instance

instance tokCmtD_timeless (c : Cluster) (t u : GoString) : Timeless (tokCmtD (GF := GF) c t u) := by
  unfold tokCmtD; infer_instance

instance tokCmtV_timeless (cl : Option Cluster) (t u : GoString) : Timeless (tokCmtV (GF := GF) cl t u) := by
  unfold tokCmtV; infer_instance

instance userTokP_timeless (cl : Option Cluster) (P : Option GoString) (t : GoString) :
    Timeless (userTokP (GF := GF) cl P t) := by
  unfold userTokP; infer_instance

/-- `userTokAt` is `clientTokAt` at `userTokP`. -/
theorem userTokAt_eq (cl : Loc) (eps : List GoString) (Γ : DistView) (cfg : go_etcd_io.etcd.client.v3.Config) :
    userTokAt (GF := GF) cl eps Γ cfg = clientTokAt cl eps (userTokP Γ.cl (principalOf cfg)) := rfl

/-- **An attempt's token fact** (`tokAttV`), in any update holding the connection's namespace. -/
theorem tokAttV_of_attempt (conn : Loc) (cl : Option Cluster) (P : Option GoString) (om md : GrpcMd) (E : CoPset)
    (hE : (↑grpcConnN : CoPset) ⊆ E) :
    attemptTokOk conn (userTokP (GF := GF) cl P) ∗ clientAttemptMd conn om md ⊢
      |={E}=> tokAttV cl P om (auth.mdTokenOf md) := by
  iintro ⟨#Ht, #Hmd⟩
  ihave Hc0 := attemptTokOk_elim conn (userTokP cl P) E hE om md $$ Ht Hmd
  imod Hc0 with Hc
  imodintro
  unfold tokAttV
  iexact Hc

instance userClientAt_persistent [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (cfg : go_etcd_io.etcd.client.v3.Config) :
    Persistent (userClientAt (GF := GF) cl api eps V Γ cfg) := by
  unfold userClientAt; infer_instance

instance authClientAt_persistent [π : NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (cfg : go_etcd_io.etcd.client.v3.Config) :
    Persistent (authClientAt (GF := GF) cl ap eps V Γ cfg) := by
  unfold authClientAt; infer_instance

/-- **An auth-on KV client's stub is over a connection whose attempts carry the principal's tokens** (C1). -/
theorem userClientAt_conn [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (hauth : Γ.auth = true) :
    userClientAt cl api eps V Γ cfg ⊢
      ∃ conn : Loc, kvObjAtC api conn eps ∗ attemptTokOk conn (userTokP Γ.cl (principalOf cfg)) ∗
        membersAt (Gg := hG.goose_globalGS) eps Γ := by
  iintro #H
  iunfold userClientAt at H
  icases H with ⟨#Hkc, -, -, #Hut⟩
  iunfold kvClientAt at Hkc
  icases Hkc with ⟨-, -, #Hkf, #Hms⟩
  iunfold userTokAt at Hut
  iunfold clientTokAt at Hut
  icases Hut with ⟨%api', %conn, #Hkf', #Hobj, #Hat, -⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hkf Hkf'
  have hapi : api' = api := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hapi
  iexists conn
  isplit
  · iexact Hobj
  isplit
  · have he : attemptTokOk (GF := GF) conn (userTokP Γ.cl (principalOf cfg)) =
        attemptTokOk conn (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokCmtV Γ.cl t u)) := rfl
    rw [he]
    iexact Hat
  iExactEq Hms; rfl

/-- **An auth-on admin client's stub is over a connection whose attempts carry the principal's tokens** (C1). -/
theorem authClientAt_conn [π : NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) :
    authClientAt cl ap eps V Γ cfg ⊢
      ∃ conn : Loc, authObjAtC ap conn eps ∗ attemptTokOk conn (userTokP Γ.cl (principalOf cfg)) ∗
        membersAt (Gg := hG.goose_globalGS) eps Γ := by
  iintro #H
  iunfold authClientAt at H
  icases H with ⟨-, -, -, -, #Haf, #Hms, #Hut⟩
  iunfold userTokAt at Hut
  iunfold clientTokAt at Hut
  icases Hut with ⟨%api', %conn, -, -, #Hat, ⟨%ap', #Haf', #Hobj⟩, -⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Haf Haf'
  have hap : ap' = ap := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hap
  iexists conn
  isplit
  · iexact Hobj
  isplit
  · have he : attemptTokOk (GF := GF) conn (userTokP Γ.cl (principalOf cfg)) =
        attemptTokOk conn (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokCmtV Γ.cl t u)) := rfl
    rw [he]
    iexact Hat
  iexact Hms

/-! ## The registrations -/

/-- An auth-on view's table is `etcdSvcOn`'s. -/
theorem etcdSvc_on (Γ : DistView) (mid : w64) (hauth : Γ.auth = true) :
    etcdSvc (GF := GF) Γ mid = etcdSvcOn Γ mid := by
  funext name
  unfold etcdSvc
  simp [hauth]

/-- **An endpoint of an auth-on view registers its member's entry** for a unary method of `etcdSvcOn`. -/
theorem isGrpcRpcMd_on_of_addr [π : NetProtoGS] {Req Rep : ProtoMsg GF} (a name : GoString) (Γ : DistView)
    (mid : w64) (hauth : Γ.auth = true) (Spec : GrpcSpecMd Req Rep) (nr : Bool)
    (h : etcdSvcOn (GF := GF) Γ mid name = some (.unary ⟨Req.wire, Rep.wire, Spec, nr⟩)) :
    etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ isGrpcRpcMd a name Spec := by
  iintro #Ha
  iunfold etcdAddrAt at Ha
  icases Ha with ⟨%σ, #Ha⟩
  iapply (isGrpcRpcMd_of_addr (σ := σ) a name (etcdSvc (GF := GF) Γ mid) Spec nr
    (by rw [etcdSvc_on Γ mid hauth]; exact h)) $$ Ha

/-- **Every endpoint of an auth-on view registers one entry** that does not depend on the member
(`KV/Put`, `KV/DeleteRange`, the `Auth` admin methods). -/
theorem isGrpcRpcsMd_on_of_members [π : NetProtoGS] {Req Rep : ProtoMsg GF} (name : GoString) (Γ : DistView)
    (hauth : Γ.auth = true) (Spec : GrpcSpecMd Req Rep) (nr : Bool)
    (h : ∀ mid, etcdSvcOn (GF := GF) Γ mid name = some (.unary ⟨Req.wire, Rep.wire, Spec, nr⟩))
    (eps : List GoString) : membersAt (Gg := hG.goose_globalGS) eps Γ ⊢ isGrpcRpcsMd eps name Spec := by
  unfold membersAt
  refine isGrpcRpcsMd_of_each name Spec
    (fun a => iprop(∃ mid : w64, callerAddrAt (Gg := hG.goose_globalGS) a Γ mid)) (fun a => ?_) eps
  iintro ⟨%mid, #Ha⟩
  ihave #Ha := callerAddrAt_authOn a Γ mid hauth $$ Ha
  iapply (isGrpcRpcMd_on_of_addr a name Γ mid hauth Spec nr (h mid)) $$ Ha

/-- **The endpoints' members** (persistent): each endpoint of `membersAt` names its member. -/
theorem membersAt_mids [π : NetProtoGS] (Γ : DistView) (hauth : Γ.auth = true) :
    ∀ eps : List GoString, membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      ∃ ms : List (GoString × w64), ⌜ms.map Prod.fst = eps⌝ ∗
        [∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2
  | [] => by
    iintro -
    iexists []
    isplitl []
    · ipureintro; rfl
    iapply BigSepL.bigSepL_nil.2; itrivial
  | a :: rest => by
    iintro #H
    iunfold membersAt at H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%mid, #Ha⟩, #Hr⟩
    ihave #Ha := callerAddrAt_authOn a Γ mid hauth $$ Ha
    ihave ⟨%ms, %hms, #Hms⟩ := membersAt_mids Γ hauth rest $$ [Hr]
    · iunfold membersAt; iexact Hr
    iexists (a, mid) :: ms
    isplitl []
    · ipureintro; simp [hms]
    iapply BigSepL.bigSepL_cons.2
    iframe #

/-- **Every endpoint registers its member's entry** (the members' entries' conjunction at every endpoint,
`anySpecMd`): for the entries that depend on the member (`KV/Range`, `KV/Txn`, the lease methods). -/
theorem isGrpcRpcsMd_on_any [π : NetProtoGS] {Req Rep : ProtoMsg GF} (name : GoString) (Γ : DistView)
    (hauth : Γ.auth = true) (S : w64 → GrpcSpecMd Req Rep) (nr : Bool)
    (h : ∀ mid, etcdSvcOn (GF := GF) Γ mid name = some (.unary ⟨Req.wire, Rep.wire, S mid, nr⟩))
    (ms : List (GoString × w64)) :
    ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) ⊢
      isGrpcRpcsMd (ms.map Prod.fst) name (anySpecMd ms (fun x => S x.2)) := by
  iintro #H
  iapply (isGrpcRpcsMd_anySpecMd ms Prod.fst name (fun x => S x.2))
  iapply (BigSepL.bigSepL_mono (PROP := IProp GF)
    (Φ := fun _ x => etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2)
    (Ψ := fun _ x => isGrpcRpcMd x.1 name (S x.2)) (l := ms)
    (fun _ => isGrpcRpcMd_on_of_addr _ name Γ _ hauth (S _) nr (h _))) $$ H

instance servedBy_persistent [π : NetProtoGS] (eps : List GoString) (Γ : DistView) (mid : w64) :
    Persistent (servedBy (GF := GF) eps Γ mid) := by
  unfold servedBy; infer_instance

/-- A member of the endpoints' list serves at one of them. -/
theorem servedBy_of_mem [π : NetProtoGS] (Γ : DistView) (ms : List (GoString × w64)) (x : GoString × w64)
    (hx : x ∈ ms) :
    etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2 ⊢ servedBy (ms.map Prod.fst) Γ x.2 := by
  iintro #Ha
  iunfold servedBy
  iexists x.1
  iframe Ha
  ipureintro
  exact List.mem_map.2 ⟨x, hx, rfl⟩

instance writeAuD_persistent (γk : KVNames) (P : Option GoString) (op : KVOp) (L₀ : List EntryModel)
    (Q : KVState → IProp GF) : Persistent (writeAuD (GF := GF) γk P op L₀ Q) := by
  unfold writeAuD; infer_instance

/-! ## The writes' entries at an attempt, the token fact taken in the update -/

/-- An attempt of a connection whose attempts carry the principal's tokens (persistent): `tokAttV`'s source. -/
def attTokV (conn : Loc) (cl : Option Cluster) (P : Option GoString) (om md : GrpcMd) : IProp GF :=
  iprop(attemptTokOk conn (userTokP (GF := GF) cl P) ∗ clientAttemptMd conn om md)

instance attTokV_persistent (conn : Loc) (cl : Option Cluster) (P : Option GoString) (om md : GrpcMd) :
    Persistent (attTokV (GF := GF) conn cl P om md) := by
  unfold attTokV; infer_instance

/-! ## Why a request was refused, for the client (#101 item 6, S12) -/

/-- **A server's reason at an attempt's token is the client's**, at its principal. -/
theorem refusalWhyD_of_V (Γ : DistView) (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog)
    (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (tok : Option GoString) (L₀ : List EntryModel)
    (ps : List apply.Perm3) (d : GoString) :
    tokAttV (GF := GF) Γ.cl P om tok ∗ refusalWhyV Γ L₀ tok ps d ⊢ refusalWhyD Γ γR P L₀ ps d := by
  unfold refusalWhyV refusalWhyD permDeniedV permDeniedD authOnV authOnD srvReqLogLb v3rpc.deniedAt
  rw [hr]
  iintro ⟨#Ht, #H1, #H2⟩
  isplit
  · iintro %hd
    ihave #H := H1 $$ %hd
    icases H with ⟨%user, %rv, %Lr, %Lu, %Lc, #Hb, #Hon, -, #Hu, #Hc, %hp⟩
    ihave %hP := principal_of_bindV Γ.cl P om ho tok user $$ [Ht Hb]
    · iframe Ht Hb
    isplit
    · iexact Hon
    iexists user, Lu, Lc
    iframe Hu Hc
    isplit
    · ipureintro; exact hP
    ipureintro; exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2⟩
  · iexact H2

/-- **The error outcome a dist call gives the transport**: the reason, for a request meeting `G`, under the update that
takes the attempt's token fact. -/
def refusedΨ (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString) (L₀ : List EntryModel)
    (ps : List apply.Perm3) (G : Prop) (d : GoString) : IProp GF :=
  iprop(|={⊤}=> (⌜G⌝ → refusalWhyD Γ γR P L₀ ps d))

/-- The transport's outcome from the server's reason, at an attempt. -/
theorem refusedΨ_of_V (Γ : DistView) (γR : ServerRaftNames) (hr : γR.raft.log = Γ.kv.rlog)
    (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc) (md : GrpcMd) (L₀ : List EntryModel)
    (ps : List apply.Perm3) (G : Prop) (d : GoString) :
    attTokV (GF := GF) conn Γ.cl P om md ∗ (⌜G⌝ → refusalWhyV Γ L₀ (auth.mdTokenOf md) ps d) ⊢
      refusedΨ Γ γR P L₀ ps G d := by
  unfold refusedΨ
  iintro ⟨#Ha, #Hw⟩
  iunfold attTokV at Ha
  imod (tokAttV_of_attempt conn Γ.cl P om md ⊤ (fun _ _ => CoPset.mem_full)) $$ Ha with #Ht
  imodintro
  iintro %hG
  ihave #Hw' := Hw $$ %hG
  iapply (refusalWhyD_of_V Γ γR hr P om ho (auth.mdTokenOf md) L₀ ps d)
  iframe Ht Hw'

/-- **Why a call failed, from the retry interceptor's error outcome** (`ifcErrOutA_direct`): of an `EtcdError` with one of
the two descriptions the outcome is the server's, and the context's error is no `EtcdError`. -/
theorem refusedD_of_out (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString) (L₀ : List EntryModel)
    (ps : List apply.Perm3) (G : Prop) (method : GoString) (addr : List GoString) (err : GoInterface) :
    ifcErrOutA (GF := GF) method addr (refusedΨ Γ γR P L₀ ps G) err ∨
        ⌜∃ e : GoInterfaceOk, err = GoInterface.ok e ∧ go_etcd_io.etcd.cache.v3.ctxErrShape e⌝ ⊢
      |={⊤}=> (⌜G⌝ → refusedD Γ γR P L₀ ps err) := by
  unfold refusedD
  iintro (H | %h)
  · ihave H := ifcErrOutA_direct method addr _ err $$ H
    iunfold directOut at H
    icases H with ⟨%d, #Hd, H⟩
    by_cases hd : d ∈ directDescs
    · ispecialize H $$ %hd
      iunfold refusedΨ at H
      imod H with #H
      imodintro
      iintro %hG %x %hx
      subst hx
      ihave %he := go_etcd_io.etcd.cache.v3.descIs_etcdError_eq x d $$ Hd
      subst he
      iapply H; ipureintro; exact hG
    · imodintro
      iintro - %x %hx
      subst hx
      ihave %he := go_etcd_io.etcd.cache.v3.descIs_etcdError_eq x d $$ Hd
      subst he
      unfold refusalWhyD
      isplit
      · iintro %h
        exact absurd (by rw [h]; simp [directDescs, authnNeverDescs]) hd
      · iintro %h
        exact absurd (by rw [h]; simp [directDescs, authnNeverDescs]) hd
  · imodintro
    iintro - %x %hx
    obtain ⟨e, he, hs⟩ := h
    rw [hx] at he
    simp only [interface.mkOk] at he
    injection he with he
    exact absurd (by rw [← he]) hs.1

/-- **`kvAu1G_of_D` at an attempt** (`kvAu1G_stash_upd`: the token fact taken each time the update is opened). -/
theorem kvAu1G_of_Datt (Γ : DistView) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (conn : Loc) (md : GrpcMd) (f : KVState → KVState) (rq : apply.IRRModel) (L₀ : List EntryModel)
    (Q : KVState → IProp GF) :
    attTokV (GF := GF) conn Γ.cl P om md ∗
        kvAu1G Γ.kv f (writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀) Q ⊢
      kvAu1G Γ.kv f (writeGrantG Γ.kv (hdrBindV Γ.cl (auth.mdTokenOf md)) rq L₀)
        (fun σ => iprop(Q σ ∗ writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ)) :=
  kvAu1G_stash_upd Γ.kv f _ _ Q _ _ (tokAttV Γ.cl P om (auth.mdTokenOf md))
    (by unfold attTokV; exact tokAttV_of_attempt conn Γ.cl P om md _ grpcConnN_kvAuM)
    (fun σ => grantD_of_V Γ P om ho (auth.mdTokenOf md) rq L₀ σ)

/-- **`etcdPutSpecVOn_D` at an attempt**: the token fact from the attempt (`attTokV`), not given. -/
theorem etcdPutSpecVOn_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (o : OpFull) (L₀ : List EntryModel) (Q : KVState → IProp GF)
    (hl : o.leaseID = W64 0 ∨ Γ.kv.lm = .revocable) :
    attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗ writeAuD Γ.kv P (.put o) L₀ Q ⊢
      etcdPutSpecVOn Γ md o (fun m => writePostD eps Γ γR P (irrPut o) L₀ Q
        (fun σ => m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧ kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧
          ¬ σ.leaseMissing o.leaseID)) (refusedΨ Γ γR P L₀ (apply.putPerms o) (o.leaseID = W64 0)) := by
  unfold etcdPutSpecVOn writeAuD
  iintro ⟨#Ha, #HL0, #Hau⟩
  iexists (fun σ => iprop(Q σ ∗
    writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrPut o) L₀ σ)), L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
  isplitr
  · iintro !> %d Hw
    iapply (refusedΨ_of_V Γ γR hr P om ho conn md L₀ _ _ d)
    iframe Ha Hw
  isplitr
  · ipureintro; exact hl
  isplitl []
  · iapply (kvAu1G_of_Datt Γ P om ho conn md _ _ L₀ Q)
    iframe Ha
    simp only [opGrantD]
    iexact Hau
  iintro %m Hm -
  unfold writePostD putStOkVOn
  iintro %mid Hs
  icases Hm with ⟨%σ, ⟨HQ, #Hg⟩, %Hp⟩
  iexists σ
  iframe HQ
  isplitr
  · ipureintro; exact ⟨Hp.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2.2⟩
  iapply (writeCheckedD_of_GL eps Γ γR hr P _ L₀ σ mid)
  iframe Hs Hg

/-- **`etcdDeleteSpecVOn_D` at an attempt** (as `etcdPutSpecVOn_Datt`). -/
theorem etcdDeleteSpecVOn_Datt [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (conn : Loc)
    (md : GrpcMd) (o : OpFull) (L₀ : List EntryModel) (Q : KVState → IProp GF) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ attTokV conn Γ.cl P om md ∗ srvReqLogLb γR L₀ ∗
        writeAuD Γ.kv P (.deleteRange o) L₀ Q ⊢
      etcdDeleteSpecVOn Γ md o (fun m => writePostD eps Γ γR P (irrDeleteRange o) L₀ Q
        (fun σ => m.deleted = W64 ((rangeIn σ.kvs o).length : Int) ∧
          m.prevs = (if o.base.prevKV then rangeIn σ.kvs o else []) ∧
          m.hdr.revision = W64 ((kvOpStep (.deleteRange o) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
          kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange o) σ))) Ψe := by
  unfold etcdDeleteSpecVOn writeAuD
  iintro ⟨#HΨe, #Ha, #HL0, #Hau⟩
  isplitr
  · iexact HΨe
  iexists (fun σ => iprop(Q σ ∗
    writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrDeleteRange o) L₀ σ))
  isplitl []
  · iexists L₀
    isplitr
    · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
    iapply (kvAu1G_of_Datt Γ P om ho conn md _ _ L₀ Q)
    iframe Ha
    simp only [opGrantD]
    iexact Hau
  iintro %m Hm -
  unfold writePostD delStOkV
  iintro %mid Hs
  icases Hm with ⟨%σ, ⟨HQ, #Hg⟩, %Hp⟩
  iexists σ
  iframe HQ
  isplitr
  · ipureintro; exact Hp
  iapply (writeCheckedD_of_GL eps Γ γR hr P _ L₀ σ mid)
  iframe Hs Hg

/-! ## A call's precondition at every member, its reply told the member -/

/-- **A spec monotone in its reply's continuation** (persistently: the conjuncts of `anySpecMd` share it). -/
def postMonoMd {Req Rep : ProtoMsg GF} (S : GrpcSpecMd Req Rep) : Prop :=
  ∀ md m (Φ Φ' : Rep.M → IProp GF) Ψe, S md m Φ Ψe ∗ □ (∀ r, Φ r -∗ Φ' r) ⊢ S md m Φ' Ψe

/-- **The precondition of a call to the endpoints of `ms`, at every attempt** (`attemptPre` at the members'
conjunction `anySpecMd`): each member's entry from the attempt (its reply `Φm mid`), and the reply with the member
that served it (`servedBy`) the caller's `Φ`. -/
theorem attemptPre_any [π : NetProtoGS] {Req Rep : ProtoMsg GF} (Γ : DistView) (conn : Loc) (om : GrpcMd)
    (ms : List (GoString × w64)) (S : w64 → GrpcSpecMd Req Rep) (hS : ∀ mid, postMonoMd (S mid)) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (Φm : w64 → Rep.M → IProp GF) :
    (□ ∀ mid md, clientAttemptMd conn om md -∗ S mid md m (Φm mid) Ψe) ∗
      (□ ∀ mid r, servedBy (ms.map Prod.fst) Γ mid -∗ Φm mid r -∗ Φ r) ∗
      ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) ⊢
      attemptPre conn om (anySpecMd ms (fun x => S x.2)) m Φ Ψe := by
  have key : ∀ (md : GrpcMd) (k : Nat) (x : GoString × w64), ms[k]? = some x →
      ((□ ∀ mid md, clientAttemptMd conn om md -∗ S mid md m (Φm mid) Ψe) ∗
        (□ ∀ mid r, servedBy (ms.map Prod.fst) Γ mid -∗ Φm mid r -∗ Φ r) ∗
        ([∗list] x ∈ ms, etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2)) ∗ clientAttemptMd conn om md ⊢
        S x.2 md m Φ Ψe := by
    intro md k x hk
    iintro ⟨⟨#Hpre, #Hpost, #Hms⟩, #Hmd⟩
    ihave #Ha := BigSepL.bigSepL_lookup (Φ := fun _ x => etcdAddrAt (Gg := hG.goose_globalGS) x.1 Γ x.2) hk $$ Hms
    ihave #Hs := servedBy_of_mem Γ ms x (List.mem_of_getElem? hk) $$ Ha
    iapply (hS x.2 md m (Φm x.2) Φ Ψe)
    isplitl []
    · iapply Hpre
      iexact Hmd
    · imodintro
      iintro %r Hr
      iapply Hpost
      · iexact Hs
      iexact Hr
  unfold attemptPre anySpecMd
  iintro ⟨#Hpre, #Hpost, #Hms⟩ %md #Hmd
  iapply (BigAndL.bigAndL_intro (key md))
  iframe Hpre Hpost Hms Hmd

/-- `Put`'s entry is monotone in its reply. -/
theorem etcdPutSpecVOn_mono (Γ : DistView) : postMonoMd (Req := pbPutRequestU) (Rep := pbPutResponse) (etcdPutSpecVOn (GF := GF) Γ) := by
  intro md o Φ Φ' Ψe
  unfold etcdPutSpecVOn
  iintro ⟨⟨%Q, %L₀, HL, #HΨ, Hl, Hu, Hk⟩, #Hw⟩
  iexists Q, L₀
  iframe HL HΨ Hl Hu
  iintro %r H1 H2
  ihave Hr := Hk $$ H1 H2
  ispecialize Hw $$ %r Hr
  iexact Hw

/-- `DeleteRange`'s entry is monotone in its reply. -/
theorem etcdDeleteSpecVOn_mono (Γ : DistView) : postMonoMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) (etcdDeleteSpecVOn (GF := GF) Γ) := by
  intro md o Φ Φ' Ψe
  unfold etcdDeleteSpecVOn
  iintro ⟨⟨#HΨ, %Q, HL, Hk⟩, #Hw⟩
  isplitr
  · iexact HΨ
  iexists Q
  iframe HL
  iintro %r H1 H2
  ihave Hr := Hk $$ H1 H2
  ispecialize Hw $$ %r Hr
  iexact Hw

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
