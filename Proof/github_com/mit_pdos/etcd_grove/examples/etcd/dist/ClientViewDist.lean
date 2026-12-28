/-
**The lease calls' client fact at the cluster view** (`notes/etcd-dist-plan.md` §18.4; #50, the etcd_safe
lead, 2026-11-25). Lean-first (no Rocq counterpart).

Definitions only. The lease contracts that were drafted here were adopted on 2026-11-26 (F2) as interim
axioms, each in its own Spec/Proof pair: `LeaseGrantDist`, `LeaseGrantLiveDist`, `LeaseLeasesGrantedDist`,
`LeaseLeasesLiveDist` (they read the view's lessor names `Γ.ls mid`: linked only after P-L1, §18.3),
`ClientLeaseLeasesDist`, `ClientLeaseTTLDist` (view-free). The KV calls' contracts are in `KVPutDist.lean`,
`KVGetDist.lean`, `KVDeleteDist.lean`, `KVCompactDist.lean`, `TxnCommitDist.lean`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CallerView
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvLease
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseGrant
public import Proof.go_etcd_io.etcd.client.v3.InvLeaseRead
public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodec

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace view

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## The lease calls (one endpoint: `LeaseLeases` is a member-local read) -/

section lease
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- What every lease draft takes of the client: `New`'s client `cl` of the one endpoint `ep` (no
proxy), its `Lease` field the `*lessor` `lp`, `ep` serving member `mid` of `Γ`. -/
def leaseClientAt [π : NetProtoGS] (cl lp : Loc) (ep : GoString)
    (V : WEnv GF) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(isNewClient cl [ep] V ∗ clientNoProxy cl ∗
    clientF cl go!"Lease" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #lp : GoInterface) ∗
    callerAddrAt (Gg := hG.goose_globalGS) ep Γ mid)

instance leaseClientAt_persistent' [π : NetProtoGS] (cl lp : Loc) (ep : GoString) (V : WEnv GF)
    (Γ : DistView) (mid : w64) : Persistent (leaseClientAt cl lp ep V Γ mid) := by
  unfold leaseClientAt; infer_instance

/-! ### The client's calls of the lease methods (#84 part 2, group L, 2026-12-04; `notes/p2-L.md`) -/

/-- The `*lessor` `lp` of a lease client reads a remote over a connection to `ep`. -/
theorem lessorRemote_of_leaseClientAt [π : NetProtoGS] (cl lp : Loc) (ep : GoString) (V : WEnv GF)
    (Γ : DistView) (mid : w64) :
    leaseClientAt cl lp ep V Γ mid ⊢ ∃ conn, lessorRemoteAtC lp conn [ep] := by
  iintro #H
  iunfold leaseClientAt at H
  icases H with ⟨#Hcl, -, #Hlf, -⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, -, -, ⟨%lp', #Hlf', #Hls⟩, -⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hlf Hlf'
  have hlp : lp' = lp := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hlp
  iunfold lessorAt at Hls
  icases Hls with ⟨%dc, %γd, %sc, %scd, %lg, %d, %γr, -, -, -, -, -, -, -, #Hrem, -, -⟩
  iapply (lessorRemoteAt_conn lp' [ep]).1 $$ Hrem

/-- A plain spec registered as an unary entry of the table `ep` serves is a registration of it. -/
theorem leaseReg_of_leaseClientAt {Req Rep : ProtoMsg GF} [π : NetProtoGS] (cl lp : Loc) (ep : GoString)
    (V : WEnv GF) (Γ : DistView) (mid : w64) (name : GoString) (S : GrpcSpec Req Rep)
    (h : etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid name =
      some (.unary ⟨Req.wire, Rep.wire, GrpcSpec.md S, false⟩))
    (hn : name ≠ go!"/etcdserverpb.KV/Range" := by decide) :
    leaseClientAt cl lp ep V Γ mid ⊢ isGrpcRpcMd ep name (GrpcSpec.md S) := by
  iintro #H
  iunfold leaseClientAt at H
  icases H with ⟨-, -, -, #Ha⟩
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hpres, -⟩
  iapply (isGrpcRpcMd_of_addr (σ := σ) ep name _ (GrpcSpec.md S) false (hpres.ne h hn)) $$ Ha

theorem etcdSvc_leaseGrant_mono (Γ : DistView) (mid : w64) (hauth : Γ.auth = false)
    (hlm : Γ.kv.lm = .mono) :
    etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseGrant" =
      some (.unary ⟨(pbLeaseGrantRequestU (GF := GF)).wire, (pbLeaseGrantResponse (GF := GF)).wire,
        GrpcSpec.md (Req := pbLeaseGrantRequestU) (Rep := pbLeaseGrantResponse)
          (etcdLeaseGrantSpecV (Gg := hG.goose_globalGS) (Γ.ls mid) Γ.kv), false⟩) := by
  apply etcdSvc_lease _ _ _ _ hauth (etcdKvSvc_lease _ _ (Or.inl rfl))
  unfold etcdLeaseSvc
  rw [if_pos rfl, hlm]
  rfl

theorem etcdSvc_leaseGrant_live (Γ : DistView) (mid : w64) (hauth : Γ.auth = false)
    (hlm : Γ.kv.lm = .revocable) :
    etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseGrant" =
      some (.unary ⟨(pbLeaseGrantRequestU (GF := GF)).wire, (pbLeaseGrantResponse (GF := GF)).wire,
        GrpcSpec.md (Req := pbLeaseGrantRequestU) (Rep := pbLeaseGrantResponse)
          (etcdLeaseGrantSpecLiveV (Gg := hG.goose_globalGS) (Γ.ls mid) Γ.kv), false⟩) := by
  apply etcdSvc_lease _ _ _ _ hauth (etcdKvSvc_lease _ _ (Or.inl rfl))
  unfold etcdLeaseSvc
  rw [if_pos rfl, hlm]
  rfl

theorem etcdSvc_leaseLeases_mono (Γ : DistView) (mid : w64) (hauth : Γ.auth = false)
    (hlm : Γ.kv.lm = .mono) :
    etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseLeases" =
      some (.unary ⟨(pbLeaseLeasesRequestU (GF := GF)).wire, (pbLeaseLeasesResponse (GF := GF)).wire,
        GrpcSpec.md (Req := pbLeaseLeasesRequestU) (Rep := pbLeaseLeasesResponse)
          (etcdLeaseLeasesSpecW (Γ.ls mid)), false⟩) := by
  apply etcdSvc_lease _ _ _ _ hauth (etcdKvSvc_lease _ _ (Or.inr (Or.inl rfl)))
  unfold etcdLeaseSvc
  rw [if_neg (by decide), if_pos rfl, hlm]
  rfl

/-- (#84 part 2 T2) In mode `none` the `LeaseLeases` entry is `etcdLeaseLeasesSpecAnyW`. -/
theorem etcdSvc_leaseLeases_none (Γ : DistView) (mid : w64) (hauth : Γ.auth = false)
    (hlm : Γ.kv.lm = .none) :
    etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseLeases" =
      some (.unary ⟨(pbLeaseLeasesRequestU (GF := GF)).wire, (pbLeaseLeasesResponse (GF := GF)).wire,
        GrpcSpec.md (Req := pbLeaseLeasesRequestU) (Rep := pbLeaseLeasesResponse)
          (etcdLeaseLeasesSpecAnyW (GF := GF)), false⟩) := by
  apply etcdSvc_lease _ _ _ _ hauth (etcdKvSvc_lease _ _ (Or.inr (Or.inl rfl)))
  unfold etcdLeaseSvc
  rw [if_neg (by decide), if_pos rfl, hlm]
  rfl

theorem etcdSvc_leaseLeases_live (Γ : DistView) (mid : w64) (hauth : Γ.auth = false)
    (hlm : Γ.kv.lm = .revocable) :
    etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseLeases" =
      some (.unary ⟨(pbLeaseLeasesRequestU (GF := GF)).wire, (pbLeaseLeasesResponse (GF := GF)).wire,
        GrpcSpec.md (Req := pbLeaseLeasesRequestU) (Rep := pbLeaseLeasesResponse)
          (etcdLeaseLeasesSpecLiveV (Gg := hG.goose_globalGS) (Γ.ls mid)), false⟩) := by
  apply etcdSvc_lease _ _ _ _ hauth (etcdKvSvc_lease _ _ (Or.inr (Or.inl rfl)))
  unfold etcdLeaseSvc
  rw [if_neg (by decide), if_pos rfl, hlm]
  rfl

theorem etcdSvc_leaseTTL (Γ : DistView) (mid : w64) (hauth : Γ.auth = false) :
    etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseTimeToLive" =
      some (.unary ⟨(pbLeaseTimeToLiveRequestU (GF := GF)).wire,
        (pbLeaseTimeToLiveResponse (GF := GF)).wire,
        GrpcSpec.md (Req := pbLeaseTimeToLiveRequestU) (Rep := pbLeaseTimeToLiveResponse)
          (etcdLeaseTTLSpecV (GF := GF)), false⟩) := by
  apply etcdSvc_lease _ _ _ _ hauth (etcdKvSvc_lease _ _ (Or.inr (Or.inr rfl)))
  unfold etcdLeaseSvc
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  rfl

/-! ### Clients of several endpoints (the lease-timing workload's `clientv3.New(Rotate(eps, c))`) -/

/-- **A lease client of the endpoints `eps`, each serving a member of `Γ` admitted by `M`**: `New`'s
client `cl` of `eps` (no proxy), its `Lease` field the `*lessor` `lp`, and every endpoint serving some
member `mid` with `M mid`. `M` says what the caller knows of the members behind the endpoints: one
endpoint of member `mid` is `leaseClientAt` (`leaseClientAtL_of_one`, at `(· = mid)`); a client of the
cluster's endpoints takes `fun _ => True` (`leaseClientAtL_of_members`). -/
def leaseClientAtL [π : NetProtoGS] (cl lp : Loc) (eps : List GoString)
    (V : WEnv GF) (Γ : DistView) (M : w64 → Prop) : IProp GF :=
  iprop(isNewClient cl eps V ∗ clientNoProxy cl ∗
    clientF cl go!"Lease" ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #lp : GoInterface) ∗
    [∗list] a ∈ eps, ∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid)

instance leaseClientAtL_persistent' [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (M : w64 → Prop) : Persistent (leaseClientAtL cl lp eps V Γ M) := by
  unfold leaseClientAtL; infer_instance

/-- A client of the one endpoint of member `mid` is a client of `[ep]` at the members `(· = mid)`. -/
theorem leaseClientAtL_of_one [π : NetProtoGS] (cl lp : Loc) (ep : GoString) (V : WEnv GF)
    (Γ : DistView) (mid : w64) :
    leaseClientAt cl lp ep V Γ mid ⊢ leaseClientAtL cl lp [ep] V Γ (· = mid) := by
  iintro #H
  iunfold leaseClientAt at H
  icases H with ⟨#Hcl, #Hnp, #Hlf, #Ha⟩
  iunfold leaseClientAtL
  isplitl []
  · iexact Hcl
  isplitl []
  · iexact Hnp
  isplitl []
  · iexact Hlf
  iapply BigSepL.bigSepL_singleton.2
  iexists mid
  isplitl []
  · ipureintro
    rfl
  iexact Ha

/-- A client of endpoints every one of which serves a member (`membersAt`) is a lease client of them at
every member. -/
theorem leaseClientAtL_of_members [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) :
    isNewClient cl eps V ∗ clientNoProxy cl ∗
      clientF cl go!"Lease" ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #lp : GoInterface) ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
    leaseClientAtL cl lp eps V Γ (fun _ => True) := by
  iintro ⟨#Hcl, #Hnp, #Hlf, #Hm⟩
  iunfold leaseClientAtL
  iunfold membersAt at Hm
  isplitl []
  · iexact Hcl
  isplitl []
  · iexact Hnp
  isplitl []
  · iexact Hlf
  iapply (BigSepL.bigSepL_mono_of_forall (PROP := IProp GF)
    (Φ := fun _ (a : GoString) => iprop(∃ mid : w64, callerAddrAt (Gg := hG.goose_globalGS) a Γ mid))
    (Ψ := fun _ (a : GoString) =>
      iprop(∃ mid : w64, ⌜(fun _ => True : w64 → Prop) mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid))
    (fun {_ _} => by
      iintro ⟨%mid, Ha⟩
      iexists mid
      isplitl []
      · ipureintro
        trivial
      iexact Ha)) $$ Hm

/-- The `*lessor` `lp` of a lease client of `eps` reads a remote over a connection to `eps`. -/
theorem lessorRemote_of_leaseClientAtL [π : NetProtoGS] (cl lp : Loc) (eps : List GoString)
    (V : WEnv GF) (Γ : DistView) (M : w64 → Prop) :
    leaseClientAtL cl lp eps V Γ M ⊢ ∃ conn, lessorRemoteAtC lp conn eps := by
  iintro #H
  iunfold leaseClientAtL at H
  icases H with ⟨#Hcl, -, #Hlf, -⟩
  iunfold isNewClient at Hcl
  icases Hcl with ⟨-, -, -, -, ⟨%lp', #Hlf', #Hls⟩, -⟩
  ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hlf Hlf'
  have hlp : lp' = lp := by
    have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
    exact (go.intoVal_inj h).symm
  subst hlp
  iunfold lessorAt at Hls
  icases Hls with ⟨%dc, %γd, %sc, %scd, %lg, %d, %γr, -, -, -, -, -, -, -, #Hrem, -, -⟩
  iapply (lessorRemoteAt_conn lp' eps).1 $$ Hrem

/-- An endpoint serving an admitted member registers `name` at a plain spec `S'` that every admitted
member's entry `S mid` is weaker than (the call's caller meets `S'`, so each member's `S mid`). -/
theorem leaseReg_of_member {Req Rep : ProtoMsg GF} [π : NetProtoGS] (a : GoString) (Γ : DistView)
    (M : w64 → Prop) (name : GoString) (S : w64 → GrpcSpec Req Rep) (S' : GrpcSpec Req Rep)
    (h : ∀ mid, M mid → etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid name =
      some (.unary ⟨Req.wire, Rep.wire, GrpcSpec.md (S mid), false⟩))
    (hw : ∀ mid, M mid → ∀ m Φ, S' m Φ ⊢ S mid m Φ)
    (hn : name ≠ go!"/etcdserverpb.KV/Range" := by decide) :
    (∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcRpcMd a name (GrpcSpec.md S') := by
  iintro ⟨%mid, %hM, #Ha⟩
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hpres, -⟩
  ihave #Hr := (isGrpcRpcMd_of_addr (σ := σ) a name _ (GrpcSpec.md (S mid)) false (hpres.ne (h mid hM) hn)) $$ Ha
  iapply (isGrpcRpcMd_mono a name (GrpcSpec.md (S mid)) (GrpcSpec.md S') (fun md m Φ Ψe => by
    iintro ⟨H, #H'⟩
    isplitl [H]
    · iapply (hw mid hM m Φ) $$ H
    iexact H')) $$ Hr

/-- Every endpoint serving an admitted member: the registrations of `name` at `eps`, at a plain spec
`S'` stronger than every admitted member's entry (`leaseReg_of_member`). -/
theorem leaseRegs_of_members {Req Rep : ProtoMsg GF} [π : NetProtoGS] (eps : List GoString)
    (Γ : DistView) (M : w64 → Prop) (name : GoString) (S : w64 → GrpcSpec Req Rep)
    (S' : GrpcSpec Req Rep)
    (h : ∀ mid, M mid → etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid name =
      some (.unary ⟨Req.wire, Rep.wire, GrpcSpec.md (S mid), false⟩))
    (hw : ∀ mid, M mid → ∀ m Φ, S' m Φ ⊢ S mid m Φ)
    (hn : name ≠ go!"/etcdserverpb.KV/Range" := by decide) :
    ([∗list] a ∈ eps, ∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcRpcsMd eps name (GrpcSpec.md S') := by
  induction eps with
  | nil => iintro -; unfold isGrpcRpcsMd; itrivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      iintro H
      ihave Ha := (BigSepL.bigSepL_singleton (PROP := IProp GF)
        (Φ := fun _ (a : GoString) =>
          iprop(∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid))).1 $$ H
      unfold isGrpcRpcsMd
      iapply (leaseReg_of_member a Γ M name S S' h hw hn) $$ Ha
    | cons b bs =>
      iintro H
      icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, Hr⟩
      unfold isGrpcRpcsMd
      isplitl [Ha]
      · iapply (leaseReg_of_member a Γ M name S S' h hw hn) $$ Ha
      · iapply ih $$ Hr

/-- **`LeaseGrant`, revocable mode, at any admitted member** (a client of several endpoints does not
know which member answers): the request asks no id; the reply's id is not `NoLease` and is live, from
some index and with the requested TTL, in the lessor of some member `mid` with `M mid`. Stronger than
every admitted member's `etcdLeaseGrantSpecLiveV (Γ.ls mid) Γ.kv` (`leaseGrantLiveM_le`). (#90, ledger
2026-12-08) The caller hands in its lease right at the view's KV names. -/
def leaseGrantLiveM (Γ : DistView) (M : w64 → Prop) :
    w64 × w64 → (LeaseGrantRespM → IProp GF) → IProp GF :=
  fun (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) =>
    iprop(kvLeaseRight Γ.kv ∗ ⌜req.2 = W64 0⌝ ∗ ∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗
      (∃ mid : w64, ⌜M mid⌝ ∗ ∃ (i : Nat) (l : Loc),
        lease.leaseLiveFrom (Γ.ls mid) i m.id l ∗ lease.leaseReqIs (Γ.ls mid) m.id req.1) -∗ Φ m)

theorem leaseGrantLiveM_le (Γ : DistView) (M : w64 → Prop) (mid : w64) (hM : M mid)
    (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) :
    leaseGrantLiveM Γ M req Φ ⊢ etcdLeaseGrantSpecLiveV (Gg := hG.goose_globalGS) (Γ.ls mid) Γ.kv req Φ := by
  unfold leaseGrantLiveM etcdLeaseGrantSpecLiveV etcdLeaseGrantSpecPlainV
  iintro ⟨#HKR, %hr, H⟩
  ileft
  iframe HKR
  isplitl []
  · ipureintro
    exact hr
  iintro %m %hm Hg
  iapply H $$ %m %hm
  iexists mid
  isplitl []
  · ipureintro
    exact hM
  iexact Hg

/-- The context's outgoing metadata, from `ctxOk`. -/
theorem outMD_of_ctxOk (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    ctxOk ci cd ⊢ ∃ om, metadata.outMD ci om := by
  iintro #H
  iunfold ctxOk at H
  icases H with ⟨-, #Ho⟩
  iunfold metadata.outgoingCtxOkC at Ho
  icases Ho with ⟨%om, #Ho⟩
  iexists om
  iexact Ho

end lease

end view
end etcd_dist
end EtcdGrove
end Perennial
