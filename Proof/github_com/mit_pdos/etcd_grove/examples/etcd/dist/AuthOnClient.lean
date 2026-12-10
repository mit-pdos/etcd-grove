/- Lean-first (no Rocq counterpart).

**The auth-on dist clients' shared facts** (#92 authd G0, 2026-12-10; `notes/p2-AO.md`): what every proof of an
`etcd_dist.authd.*_dist` contract over the client's generic specs (`kv.Put.specG`, ..., `authClient.*.spec`,
`lessor.*.spec`) takes from its client predicate and the view, so that the entry's `_D` direction
(`AuthOn*.lean`) applies at each attempt.

* **The attempts' tokens** (C1, `userTokAt`): `userClientAt`/`authClientAt`/`leaseUserAt` give the client's stub over
  a connection `conn` whose attempts carry a token the log binds to the principal, or the context's own
  (`attemptTokOk conn (authon.userTokP Γ.kv.rlog (principalOf cfg))`; `userClientAt_conn`, `authClientAt_conn`,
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
    imod (h0 $$ HPre') with #HP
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

instance userTokP_timeless (γl : GName) (P : Option GoString) (t : GoString) :
    Timeless (userTokP (GF := GF) γl P t) := by
  unfold userTokP; infer_instance

/-- `userTokAt` is `clientTokAt` at `userTokP`. -/
theorem userTokAt_eq (cl : Loc) (eps : List GoString) (Γ : DistView) (cfg : go_etcd_io.etcd.client.v3.Config) :
    userTokAt (GF := GF) cl eps Γ cfg = clientTokAt cl eps (userTokP Γ.kv.rlog (principalOf cfg)) := rfl

/-- **An attempt's token fact** (`tokAttV`), in any update holding the connection's namespace. -/
theorem tokAttV_of_attempt (conn : Loc) (γl : GName) (P : Option GoString) (om md : GrpcMd) (E : CoPset)
    (hE : (↑grpcConnN : CoPset) ⊆ E) :
    attemptTokOk conn (userTokP (GF := GF) γl P) ∗ clientAttemptMd conn om md ⊢
      |={E}=> tokAttV γl P om (auth.mdTokenOf md) := by
  iintro ⟨#Ht, #Hmd⟩
  imod (attemptTokOk_elim conn (userTokP γl P) E hE om md $$ Ht Hmd) with Hc
  imodintro
  unfold tokAttV
  iexact Hc

/-- **An auth-on KV client's stub is over a connection whose attempts carry the principal's tokens** (C1). -/
theorem userClientAt_conn [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) :
    userClientAt cl api eps V Γ cfg ⊢
      ∃ conn : Loc, kvObjAtC api conn eps ∗ attemptTokOk conn (userTokP Γ.kv.rlog (principalOf cfg)) ∗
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
  iframe #

/-- **An auth-on admin client's stub is over a connection whose attempts carry the principal's tokens** (C1). -/
theorem authClientAt_conn [π : NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) :
    authClientAt cl ap eps V Γ cfg ⊢
      ∃ conn : Loc, authObjAtC ap conn eps ∗ attemptTokOk conn (userTokP Γ.kv.rlog (principalOf cfg)) ∗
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
  iframe #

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
    (h : ∀ mid, etcdSvcOn (GF := GF) Γ mid name = some (.unary ⟨Req.wire, Rep.wire, Spec, nr⟩)) :
    ∀ eps : List GoString, membersAt (Gg := hG.goose_globalGS) eps Γ ⊢ isGrpcRpcsMd eps name Spec
  | [] => by iintro -; unfold isGrpcRpcsMd; itrivial
  | [a] => by
    iintro #H
    iunfold membersAt at H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%mid, #Ha⟩, -⟩
    unfold isGrpcRpcsMd
    iapply (isGrpcRpcMd_on_of_addr a name Γ mid hauth Spec nr (h mid)) $$ Ha
  | a :: b :: rest => by
    iintro #H
    iunfold membersAt at H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨%mid, #Ha⟩, #Hr⟩
    unfold isGrpcRpcsMd
    isplitl []
    · iapply (isGrpcRpcMd_on_of_addr a name Γ mid hauth Spec nr (h mid)) $$ Ha
    · iapply (isGrpcRpcsMd_on_of_members name Γ hauth Spec nr h (b :: rest))
      iunfold membersAt
      iexact Hr

/-- **The endpoints' members** (persistent): each endpoint of `membersAt` names its member. -/
theorem membersAt_mids [π : NetProtoGS] (Γ : DistView) :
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
    ihave ⟨%ms, %hms, #Hms⟩ := membersAt_mids Γ rest $$ [Hr]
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

end client

end authon
end etcd_dist
end EtcdGrove
end Perennial
