/- Lean-first (no Rocq counterpart).

**The `LeaseKeepAlive` stream at a dist client** (#101 item 2, 2026-12-21): an auth-off, revocable-mode
table's keep-alive entry (`etcdSvc_ka`), and from it the registrations a client's lessor needs at an endpoint
serving a member of the view: `isGrpcStreamMd` at the view's content (`ka_stream_at`, `ka_streams_at`, for
`KeepAliveOnce`) and `leaseKAStreamOk` (for `KeepAlive`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientViewDist
public import Proof.go_etcd_io.etcd.client.v3.InvLessor
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveReqCodec

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client

section table
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- An auth-off, revocable-mode table's `LeaseKeepAlive` entry is `etcdLeaseSvc`'s. -/
theorem etcdSvc_ka (Γ : DistView) (mid : w64) (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable) :
    etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseKeepAlive" =
      some (.stream ⟨kaReqWire, kaRespWire, kaUpV, fun _ => etcdKaDnV Γ.kv, fun _ => etcdKaSpecV Γ.kv⟩) := by
  unfold etcdSvc etcdKvSvc etcdKvSvcW etcdLeaseSvc
  simp (config := { decide := true }) [hauth, hlm]

/-- **An endpoint serving a member of the view registers the keep-alive stream at the view's content.** -/
theorem ka_stream_at [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64) (hauth : Γ.auth = false)
    (hlm : Γ.kv.lm = .revocable) :
    callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢
      isGrpcStreamMd (Req := pbLeaseKeepAliveRequestU) (Rep := pbLeaseKeepAliveResponse) a
        go!"/etcdserverpb.Lease/LeaseKeepAlive" kaUpV (fun _ => etcdKaSpecV Γ.kv) := by
  iintro #Ha
  iunfold callerAddrAt at Ha
  icases Ha with ⟨%σ, %Svc, #Ha, %hentry, -⟩
  iapply (isGrpcStreamMd_of_addr (Req := pbLeaseKeepAliveRequestU) (Rep := pbLeaseKeepAliveResponse) (σ := σ)
    a go!"/etcdserverpb.Lease/LeaseKeepAlive" Svc kaUpV (fun _ => etcdKaDnV Γ.kv) (fun _ => etcdKaSpecV Γ.kv)
    (hentry.ne (etcdSvc_ka Γ mid hauth hlm) (by decide))) $$ [Ha]
  iframe Ha
  iintro !> %md %γs
  iapply (etcdKaSpecV_own (GF := GF) Γ.kv) $$ %γs

/-- **Every endpoint of a lease client registers the keep-alive stream at the view's content.** -/
theorem ka_streams_at [π : NetProtoGS] (Γ : DistView) (M : w64 → Prop) (hauth : Γ.auth = false)
    (hlm : Γ.kv.lm = .revocable) :
    ∀ eps : List GoString,
      ([∗list] a ∈ eps, ∃ mid : w64, ⌜M mid⌝ ∗ callerAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcStreamsMd (Req := pbLeaseKeepAliveRequestU) (Rep := pbLeaseKeepAliveResponse) eps
        go!"/etcdserverpb.Lease/LeaseKeepAlive" (fun _ => kaUpV) (fun _ _ => etcdKaSpecV Γ.kv)
  | [] => by
    iintro -
    simp only [isGrpcStreamsMd]
    itrivial
  | [a] => by
    simp only [isGrpcStreamsMd]
    iintro Hm
    icases (BigSepL.bigSepL_cons).1 $$ Hm with ⟨⟨%mid, -, #Ha⟩, -⟩
    iapply ka_stream_at a Γ mid hauth hlm $$ Ha
  | a :: b :: rest => by
    have ih := ka_streams_at Γ M hauth hlm (b :: rest)
    simp only [isGrpcStreamsMd]
    iintro Hm
    icases (BigSepL.bigSepL_cons).1 $$ Hm with ⟨⟨%mid, -, #Ha⟩, Hr⟩
    isplitl []
    · iapply ka_stream_at a Γ mid hauth hlm $$ Ha
    iapply ih $$ Hr

/-- The view's requests at zero bounds carry its content. -/
theorem kaUpZero_V : ⊢ kaUpZero (GF := GF) kaUpV := by
  unfold kaUpZero kaUpV
  iintro !> %j %id
  ipureintro
  exact ⟨rfl, rfl⟩

/-- **An endpoint serving a member of the view serves the keep-alive stream** (`leaseKAStreamOk`, what
`lessor.KeepAlive` takes). -/
theorem leaseKAStreamOk_at [π : NetProtoGS] (a : GoString) (Γ : DistView) (mid : w64)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable) :
    callerAddrAt (Gg := hG.goose_globalGS) a Γ mid ⊢ leaseKAStreamOk a := by
  iintro #Ha
  ihave #Hs := ka_stream_at a Γ mid hauth hlm $$ Ha
  unfold leaseKAStreamOk
  iexists kaUpV, etcdKaSpecV Γ.kv
  iframe Hs
  iapply kaUpZero_V

/-- Every endpoint that the lessor can select on reconnect serves the same
keep-alive protocol. No particular server is pinned for a session. -/
theorem lessorKA_of_endpoints [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) (M : w64 → Prop) (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable) :
    view.leaseClientAtL cl lp eps V Γ M ⊢ lessorAt lp eps ∗ leaseKAStreamsOk eps := by
  iintro #H
  iunfold view.leaseClientAtL at H
  icases H with ⟨#Hcl, -, #Hlf, #Hms⟩
  isplitl []
  · iunfold isNewClient at Hcl
    icases Hcl with ⟨-, -, -, -, ⟨%lp', #Hlf', #Hls⟩, -⟩
    ihave %Hag := typedPointsto_agree_wand _ _ _ _ _ $$ Hlf Hlf'
    have hlp : lp' = lp := by
      have h := ((interface_mkOk_inj _ _ _ _).1 Hag).2
      exact (go.intoVal_inj h).symm
    subst hlp
    iexact Hls
  unfold leaseKAStreamsOk
  iexists kaUpV, etcdKaSpecV Γ.kv
  isplitl []
  · iapply ka_streams_at Γ M hauth hlm eps $$ Hms
  iapply kaUpZero_V

/-- **What `lessor.KeepAlive` takes of a lease client of one endpoint**: the `*lessor`'s `lessorAt` and the
endpoint's keep-alive stream (`leaseKAStreamOk_at`). -/
theorem lessorKA_of_leaseClientAtL [π : NetProtoGS] (cl lp : Loc) (a : GoString) (V : WEnv GF)
    (Γ : DistView) (M : w64 → Prop) (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable) :
    view.leaseClientAtL cl lp [a] V Γ M ⊢ lessorAt lp [a] ∗ leaseKAStreamOk a := by
  exact lessorKA_of_endpoints cl lp [a] V Γ M hauth hlm

end table

end etcd_dist
end EtcdGrove
end Perennial
