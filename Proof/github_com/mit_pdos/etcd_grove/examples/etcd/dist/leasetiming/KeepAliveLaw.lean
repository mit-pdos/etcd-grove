/-
Lean-first (no Rocq counterpart).

**`keepAliveOnce.law` from `lessor.KeepAliveOnce.spec`** (#90 E3, ledger Session 59): the law (`ClientLaws.lean`) is
`(*lessor).KeepAliveOnce` at the members' `LeaseKeepAlive` entries (E2 (ii-b), `S2Interim.lean`: content
`leaseKAUpV Γ.kv`, specification `etcdLeaseKASpecV Γ.kv`; `leaseKAStreams_of_members`), the request sent at the
caller's reading `τ0` with a grant witness (`oτ0 := some τ0`, `oPg0 := some []`: `leaseKAUpV` reads only whether it is
there), whose content the caller's `grantSeenK Γ.kv L` gives. A reply of TTL `> 0` is the member's promise under S3
(`lease.xS3.intro`), of the id's grant `g` the caller names; a reply of TTL `0` is the member's `leaseEndedK`, the
expiry evidence for the holder of the right. As `GrantLaw.lean`/`RevokeLaw.lean`: defs tier (no linked result); the
workload's linking passes `lessor.KeepAliveOnce.wp_proof`.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClientLaws
public import Spec.go_etcd_io.etcd.client.v3.lessor__KeepAliveOnce
public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRealTime

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net client Clock go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist etcd_dist.view

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode

theorem etcdKvSvc_leaseKA (γk : KVNames) :
    etcdKvSvc (GF := GF) (Gg := hG.goose_globalGS) γk go!"/etcdserverpb.Lease/LeaseKeepAlive" = none := by
  unfold etcdKvSvc etcdKvSvcW
  simp (config := { decide := true })

/-- In the revocable mode the `LeaseKeepAlive` entry is E2's stream entry at the view's KV names. -/
theorem etcdSvc_leaseKA_live (Γ : DistView) (mid : w64) (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable) :
    etcdSvc (GF := GF) (Gg := hG.goose_globalGS) Γ mid go!"/etcdserverpb.Lease/LeaseKeepAlive" =
      some (.stream ⟨(pbLeaseKeepAliveRequest (GF := GF)).wire, (pbLeaseKeepAliveResponse (GF := GF)).wire,
        leaseKAUpV (Gg := hG.goose_globalGS) Γ.kv, etcdLeaseKADnV (Gg := hG.goose_globalGS) Γ.kv,
        etcdLeaseKASpecV (Gg := hG.goose_globalGS) Γ.kv⟩) := by
  apply etcdSvc_lease _ _ _ _ hauth (etcdKvSvc_leaseKA _)
  unfold etcdLeaseSvc
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, hlm]

/-- An endpoint serving an admitted member registers `LeaseKeepAlive` at E2's content and specification. -/
theorem leaseKAStream_of_member [π : NetProtoGS] (a : GoString) (Γ : DistView) (M : w64 → Prop)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable) :
    (∃ mid : w64, ⌜M mid⌝ ∗ etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcStreamMd (Req := pbLeaseKeepAliveRequest) (Rep := pbLeaseKeepAliveResponse) a
        go!"/etcdserverpb.Lease/LeaseKeepAlive" (leaseKAUpV (Gg := hG.goose_globalGS) Γ.kv)
        (etcdLeaseKASpecV (Gg := hG.goose_globalGS) Γ.kv) := by
  iintro ⟨%mid, %-, #Ha⟩
  iunfold etcdAddrAt at Ha
  icases Ha with ⟨%σ, #Ha⟩
  iapply (isGrpcStreamMd_of_addr (σ := σ) a _ _ _ _ _ (etcdSvc_leaseKA_live Γ mid hauth hlm))
  isplitl []
  · iexact Ha
  iintro !> %md %γ
  unfold etcdLeaseKASpecV
  iintro !> %j %r H
  iexact H

/-- Every endpoint serving an admitted member: the `LeaseKeepAlive` registrations at `eps`. -/
theorem leaseKAStreams_of_members [π : NetProtoGS] (eps : List GoString) (Γ : DistView) (M : w64 → Prop)
    (hauth : Γ.auth = false) (hlm : Γ.kv.lm = .revocable) :
    ([∗list] a ∈ eps, ∃ mid : w64, ⌜M mid⌝ ∗ etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid) ⊢
      isGrpcStreamsMd (Req := pbLeaseKeepAliveRequest) (Rep := pbLeaseKeepAliveResponse) eps
        go!"/etcdserverpb.Lease/LeaseKeepAlive" (fun _ => leaseKAUpV (Gg := hG.goose_globalGS) Γ.kv)
        (fun _ => etcdLeaseKASpecV (Gg := hG.goose_globalGS) Γ.kv) := by
  induction eps with
  | nil => iintro -; unfold isGrpcStreamsMd; itrivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      iintro H
      ihave Ha := (BigSepL.bigSepL_singleton (PROP := IProp GF)
        (Φ := fun _ (a : GoString) =>
          iprop(∃ mid : w64, ⌜M mid⌝ ∗ etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid))).1 $$ H
      unfold isGrpcStreamsMd
      iapply (leaseKAStream_of_member a Γ M hauth hlm) $$ Ha
    | cons b bs =>
      iintro H
      icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, Hr⟩
      unfold isGrpcStreamsMd
      isplitl [Ha]
      · iapply (leaseKAStream_of_member a Γ M hauth hlm) $$ Ha
      · iapply ih $$ Hr

/-- What the law's caller makes of a first response `r` to the request `q` (E2's `etcdLeaseKADnV`, past its `upAt`). -/
def kaReadV (Γ : DistView) (q : KaReqM) (r : w64 × w64) : IProp GF :=
  iprop(⌜r.1 = q.id⌝ ∗
    ((⌜r.2 = W64 0⌝ ∗ □ (⌜q.oPg.isSome⌝ -∗ etcd_dist.leaseEndedK (Gg := hG.goose_globalGS) Γ.kv q.id)) ∨
     (⌜0 < sint.Z r.2⌝ ∗ □ (⌜lease.xS3⌝ -∗ ∀ τ0 : Nat, ⌜q.oτ = some τ0⌝ -∗
        validUntilK Γ.kv q.id (promiseUntilK (τ0 : Rat) r.2)))))

/-- **`keepAliveOnce.law` holds of `(*lessor).KeepAliveOnce`** (`lessor.KeepAliveOnce.spec`; see the file header). -/
theorem keepAliveOnce_law_holds (wp_KAO : lessor.KeepAliveOnce.spec (GF := GF) (hG := hG)) :
    keepAliveOnce.law (GF := GF) (hG := hG) := by
  intro π cl lp eps V Γ M ctx cd L g τ0 hlm hauth _ hS3
  iintro %Φ ⟨#Pc, Hlt, #Hlc, #Hctx, #Hce, #Hrt, #Htie, #Hic, #Hgs, #Heof⟩ HΦ
  icases view.lessorRemote_of_leaseClientAtL cl lp eps V Γ M $$ Hlc with ⟨%conn, #Hrem⟩
  ihave #Hlc' := Hlc
  iunfold leaseClientAtL at Hlc'
  icases Hlc' with ⟨-, -, -, #Hms⟩
  ihave #Hregs := leaseKAStreams_of_members eps Γ M hauth hlm $$ Hms
  wp_apply (wp_KAO lp conn eps (leaseKAUpV (Gg := hG.goose_globalGS) Γ.kv)
      (fun _ md => etcdLeaseKASpecV (Gg := hG.goose_globalGS) Γ.kv md) (kaReadV Γ) ctx cd L (some τ0) (some []))
      $$ [$Hlt] as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    isplitl []
    · iintro !>
      unfold leaseKAUpV
      isplitl []
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitl []
      · unfold realTimeLbXG
        iexists ‹ExtSemantics clockExt›, ‹ClockSemOk›, ‹HasExt clockExt›, τ0
        iframe Hrt
        ipureintro; exact Rat.le_refl
      · iintro !> %_
        iexact Hgs
    · iintro !> %a %md %γs %Dn HS
      iunfold etcdLeaseKASpecV at HS
      icases HS with #HS
      iintro !> %r HD
      ihave HD' := HS $$ %0 %r HD
      iunfold etcdLeaseKADnV at HD'
      icases HD' with ⟨%q, #Hup, %Hid, Harm⟩
      iexists q
      isplitl []
      · iunfold kaUpAtV at Hup
        unfold upAt
        iexact Hup
      · unfold kaReadV
        iframe Harm
        ipureintro; exact Hid
  icases Hres with (⟨%Hrn, %r, #Hka, Hr, %Hcase⟩ | %Hf)
  · iunfold keepAliveRespAt at Hka
    icases Hka with ⟨-, #Httl⟩
    iunfold kaReadV at Hr
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; exact Hrn
    iexists r.2
    iframe Httl
    rcases Hcase with ⟨Herr, ht⟩ | ⟨Herr, ht⟩
    · icases Hr with ⟨-, (⟨%h0, -⟩ | ⟨-, #Hv⟩)⟩
      · rw [h0] at ht
        have h00 : sint.Z (W64 0) = 0 := rfl
        exfalso; omega
      ileft
      isplitl []
      · ipureintro; exact ⟨Herr, ht⟩
      iexists g
      isplitl []
      · ihave #H := Hv $$ %(lease.xS3.intro hS3) %τ0 %rfl
        rw [validUntil_eq_K, promiseUntil_eq_K]
        iexact H
      · ileft; ipureintro; rfl
    · icases Hr with ⟨-, (⟨-, #He⟩ | ⟨%hpos, -⟩)⟩
      · iright
        isplitl []
        · ipureintro; exact ⟨Herr, ht⟩
        iintro Htk
        iunfold revokeTok at Htk
        ihave #He' := He $$ %rfl
        iunfold etcd_dist.leaseEndedK at He'
        iapply He'
        iexact Htk
      · exfalso; omega
  · iapply HΦ
    iframe Hlt
    iright
    ipureintro
    exact Hf

end law

end leasetiming
end EtcdGrove
end Perennial
