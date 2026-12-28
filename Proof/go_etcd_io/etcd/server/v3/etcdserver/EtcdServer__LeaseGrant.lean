/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__LeaseGrant.lean`. Lean-first (no
Rocq counterpart); the lease-grant plan's 2.5 (2026-11-03). Its callees: the id generator's `Next`,
the span's (`Tracer.Start`, `WithAttributes`, `Int64`, the request's `GetTTL`), `requireAuthInfo`
(`nil` with auth off) and `raftRequest` (the grant proposed through `reqPropOk`'s grant disjunct, its
answer `grantAnsM`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseGrant
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__requireAuthInfo
public import Spec.go_etcd_io.etcd.pkg.v3.idutil.Generator__Next
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__GetTTL
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Spec.go_opentelemetry_io.otel.attribute.Int64
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.StartLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeGhost
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantPrefixFresh

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (#90 S8c, ledger pg53/pg77) **A revocable grant's promise, from its commit's output** (`grantOutK`) and the
answer's TTL (`apply.grantRespIs`'s, at the KV names' minimum, `isServerReqM_mt`): the grant-once token taken
(`kvRes_take`), the promise justified at the grant's claim (`promiseOkK_grant`, `0 ≤ D` from `kvInv_D`) and minted
(`promiseK_mint`). -/
theorem grantOut_mint (γs : ServerRaftNames) (γk : KVNames) (rq : apply.IRRModel) (i ttl t : w64)
    (oτ0 : Option Nat) (γg : GName) (L : List EntryModel) (r : Loc)
    (hr : γk.lm = .revocable → rqRevGrantId γk.lm rq = some i) (hg : rq.leaseGrant = some ⟨i, ttl⟩)
    (htt : sint.Z ttl ≤ sint.Z t ∧ sint.Z t ≤ maxLeaseTTL ∧ t = lease.grantTTL γk.lt.mt ttl) :
    ⊢ kvInv (GF := GF) γs γk -∗ grantOutK γk rq ((oτ0.getD 0 : Nat) : Rat) γg L -∗ kvResTok γg -∗ £ 1 -∗ £ 1 -∗
      structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" r ↦□ i -∗
      structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" r ↦□ t -∗
      |={⊤}=> (⌜γk.lm = .revocable⌝ -∗ ∃ (gid t c : w64),
        structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" r ↦□ gid ∗
        structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" r ↦□ t ∗ grantedOnceK γk gid ∗
        (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ validUntilUnderK γk gid c (promiseUntilK ((τ0 : Nat) : Rat) t))) := by
  obtain ⟨h1, h2, h3⟩ := htt
  subst h3
  by_cases hrv : γk.lm = .revocable
  · have hri := hr hrv
    unfold grantOutK
    rw [hri, hg]
    iintro #Hkv ⟨#Hgs, #Hst, #Hpw, #Hnl, #Hres⟩ Htokg Hlc1 Hlc2 #HID #HTTL
    ihave %hD := kvInv_D γs γk $$ Hkv
    ihave #Hpinv : inv promiseN (promiseInvK (GF := GF) γk) $$ []
    · iunfold kvInv at Hkv
      icases Hkv with ⟨-, -, #Hl, -⟩
      iunfold leaseTimeInvK at Hl
      icases Hl with ⟨#H, -⟩
      iexact H
    ihave ⟨#Hw, #Httl⟩ := Hpw $$ %(Int.le_trans h1 h2)
    ihave #Hok := promiseOkK_grant γk i (kvClaim γk L) (((oτ0.getD 0 : Nat) : Rat)) _ hD $$ Hw Hgs Hst Httl Hnl
    imod kvRes_take γg _ (kvModelSt γk L) ⊤ CoPset.subseteq_top $$ Hres Htokg Hlc1 with Hgo
    imod promiseK_mint γk i _ _ $$ Hpinv Hlc2 Hok with #Hvu
    imodintro
    iintro %_
    iexists i, lease.grantTTL γk.lt.mt ttl, kvClaim γk L
    iframe HID HTTL
    isplitl [Hgo]
    · iunfold grantedOnceK; iexact Hgo
    iintro %τ0 %hτ
    have hq : (((oτ0.getD 0 : Nat) : Rat)) = ((τ0 : Nat) : Rat) := by rw [hτ]; rfl
    rw [← hq]
    iexact Hvu
  · iintro - - - - - - -
    imodintro
    iintro %h
    exact absurd h hrv

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem EtcdServer.LeaseGrant.wp_proofAt (G : w64 × w64 → w64 → IProp GF)
    (hNext : idutil.Generator.Next.spec (GF := GF) (hG := hG))
    (hAuth : EtcdServer.requireAuthInfo.specC (GF := GF) (hG := hG))
    (hRR0 : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hTTL : LeaseGrantRequest.GetTTL.spec (GF := GF) (hG := hG))
    (hTS : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hI64 : «attribute».Int64.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseGrant.specAt (GF := GF) (hG := hG) G := by
  intro s E ρ ctx cd tok r ttl id0 Q n oτ0
  have hRR := hRR0 s E ρ
  wp_start as ⟨%hg, #Hsrv, #Hau, #Hn, Hlt, Hrd, #Hcred, #Hctx, #Hlib, #HtokC, #Hdis, #Hspc, #Hst, Hreq, Hperm, #Hrto, #Hobserve⟩
  -- (#90 S8c) the request's time bound, or `0` (`realTimeLbKO_getD`); the KV names' facts for the grant's promise
  imod realTimeLbKO_getD ρ.kv oτ0 $$ Hrto with #Hrt
  ihave %hmtE := isServerReqM_mt _ s E ρ $$ Hsrv
  ihave #HkvI := isServerReqM_kvInv _ s E ρ $$ Hsrv
  obtain ⟨hlg, hrev⟩ := hg
  iunfold leaseGrantReqOwn at Hreq
  icases Hreq with ⟨%c0, Hreq, %hc0⟩
  obtain ⟨rfl, rfl, hsz⟩ := hc0
  iunfold EtcdPb.leaseGrantReqOwnC at Hreq
  iunfold EtcdPb.leaseGrantReqOwnAt at Hreq
  iunfold EtcdPb.leaseGrantReqOwnV at Hreq
  icases Hreq with ⟨%sc0, %vr, Hreq, ⟨⟨%dur, HLU⟩, %hvr⟩, -⟩
  obtain ⟨cttl, cid, cuf⟩ := c0
  obtain ⟨hvt, hvi, hvu⟩ := hvr
  simp only at hvt hvi hvu ⊢
  subst hvt hvi
  ihave ⟨Hreq, %hr⟩ := typedPointsto_not_null_dup _ _ _ $$ Hreq
  iStructNamedSuffix Hreq "Q"
  irename IDQ => HID
  ihave ⟨⟨%v, #Hf⟩, -⟩ := (isServerReqM_split _ s E ρ).1 $$ Hsrv
  iunfold srvReqFieldsAtM at Hf
  icases Hf with ⟨#Hgen, #HidG, -⟩
  ihave #Pid : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.idutil $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, ⟨%tr, #Htr⟩, -⟩, -⟩
  (try wp_auto)
  -- the loop: a fresh id while `r.ID` is `0`
  -- (the lease-expiry plan's E3 (b)) in the revocable mode, the generated id's claim right kept
  ihave HI : (∃ i : w64, structFieldRef etcdserverpb.LeaseGrantRequest go!"ID" r ↦ i ∗
      (⌜i = W64 0 ∨ ρ.kv.lm ≠ .revocable⌝ ∨
        ∃ u : w64, ⌜i = u &&& leaseIdMask ∧ idPfx u = ρ.ids.pfx⌝ ∗ idUnclaimed ρ.ids u)) $$ [HID]
  · iexists _; iframe HID; ileft; ipureintro
    by_cases hm : ρ.kv.lm = .revocable
    · exact Or.inl (hrev hm)
    · exact Or.inr hm
  wp_for HI
  icases HI with ⟨HI, Hu⟩
  (try wp_auto)
  wp_if_destruct
  · iclear Hu
    imod Hcred with Hc
    wp_apply hNext ρ.ids v.gen (srvFloorFact E) $$ [Hc] as %nid ⟨Hfr, -⟩
    · iframe #; iframe Hc
    (try wp_auto)
    wp_for_post
    iframe
    iexists _; iframe
    iright
    iunfold idFresh at Hfr
    icases Hfr with ⟨Hun, -, %Hpf⟩
    iexists nid; iframe Hun
    ipureintro; exact ⟨rfl, Hpf⟩
  have hid : i ≠ W64 0 := fun h => Hif (by subst h; rfl)
  rw [decide_eq_false hid]; simp only [Bool.false_eq_true, ↓reduceIte]
  (try wp_auto)
  wp_apply hI64 as %kv1 -
  (try wp_auto)
  wp_apply hTTL r vr.TTL' _ $$ [TTLQ] as TTLQ
  · iframe #; iframe TTLQ
  (try wp_auto)
  wp_apply hI64 as %kv2 -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨-, -⟩
  (try wp_auto)
  wp_apply hWA as %opt -
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨-, -⟩
  (try wp_auto)
  wp_apply (traceutil.Tracer.Start.spec_txn hTS) tr ctx cd _ _ $$ [] as %ctx1 %sp ⟨⟨%vs1, #Hctx1t, Hctx1w⟩, #Hctr1, #Hmd1, #Hsp, #Hspw, #Hst1, #Hlibw, -⟩
  · iframe #; iunfold mvcc.txnCtx; iright; iexact Hctx
  ihave #Hstc1 := Hst1 $$ Hst
  ihave #Hctx1 := Hctx1w $$ Hctx
  ihave #Hlib1 := Hlibw $$ Hlib
  ihave #Hspc1 := Hspw $$ Hspc
  -- (sweep repairs 1, B2) the request context's start time, kept by `Start`
  ihave #Hstc1 := Hst1 $$ Hst
  ihave #HspR := trace.isSpan_raw (GF := GF) _ $$ Hsp
  iunfold trace.isSpanRaw at HspR
  icases HspR with ⟨%si, %Hsi, #HEnd, -, -⟩
  subst Hsi
  (try wp_auto)
  -- `requireAuthInfo`: `nil` with auth off; with auth on, its error is returned
  ihave #HtokE := auth.ctxToken_transfer_gate ρ.kv.au ctx ctx1 tok $$ [$Hmd1 $HtokC]
  wp_apply hAuth s E ctx1 _ n tok ρ.kv.au $$ [Hrd] as %aerr ⟨Hrd, #HaeC, #Hfrom, -⟩
  · iframe #; iframe Hrd
  ihave #Hae := authedOutB_of_C s E.authMode n _ aerr $$ HaeC
  (try wp_auto)
  rcases aerr with ae | _
  · -- refused
    (try wp_auto)
    wp_apply HEnd
    (try wp_auto)
    iapply HΦ
    iframe Hlt Hrd
    iright
    iunfold authedOutB at Hae
    icases Hae with ⟨#HaE, -⟩
    iframe HaE
    ipureintro; exact ⟨rfl, by intro h; cases h⟩
  ihave #Hfr := Hfrom $$ %rfl
  (try wp_auto)
  -- `&pb.InternalRaftRequest{LeaseGrant: r}`
  let rq : apply.IRRModel := irrLeaseGrant i vr.TTL'
  have Hk : apply.dispatchKind rq = .leaseGrant := by
    simp [rq, irrLeaseGrant, apply.dispatchKind, apply.irrEmpty]
  have Hgk : apply.grantKindOk rq := by
    refine ⟨Hk, by simp [rq, irrLeaseGrant, apply.needAdminPermission, apply.irrEmpty],
      by simp [rq, irrLeaseGrant, apply.noSideEffect, apply.irrEmpty], ?_⟩
    intro g hg'
    simp only [rq, irrLeaseGrant, Option.some.injEq] at hg'
    subst hg'; exact hid
  have Hgp : grantPropOk ρ.kv.lm rq := ⟨KVNames.lm_of_lg_true hlg, Hgk⟩
  have Hshape : rqShape ρ.kv.lm rq := rqShape_grant _ _ Hgp
  -- (the lease-expiry plan's E3 (b)) in the revocable mode, the generated id's claim right
  ihave Hgo : grantIdOwn ρ.kv rq $$ [Hu]
  · by_cases hm : ρ.kv.lm = .revocable
    · have hr : rqRevGrantId ρ.kv.lm rq = some i := by
        unfold rqRevGrantId; rw [if_pos ⟨hm, Hk⟩]; rfl
      iunfold grantIdOwn
      rw [hr]
      icases Hu with (%Hu | Hu)
      · exfalso; rcases Hu with h | h
        · exact hid h
        · exact h hm
      iexact Hu
    · iapply grantIdOwn_nonRev ρ.kv rq hm
  iunfold grantObserve at Hobserve
  icases Hobserve with ⟨%P, #Hprior, #Hobserve⟩
  ihave Hfresh : iprop(|={⊤}=> grantIdOwn ρ.kv rq ∗ ⌜i ∉ srvGrantLog P⌝) $$ [Hgo]
  · icases Hprior with (%hp | ⟨%hm, #HP⟩)
    · subst P; imodintro; iframe Hgo; ipureintro; exact List.not_mem_nil
    · have hr : rqRevGrantId ρ.kv.lm rq = some i := by
        unfold rqRevGrantId; rw [ite_eq_left ⟨hm, Hk⟩]; rfl
      iapply grantIdOwn_fresh ρ.raft ρ.kv rq P i hm hr $$ [$HkvI $HP $Hgo]
  imod Hfresh with ⟨Hgo, %hfresh⟩
  -- the request, its id chosen, frozen for the proposal
  ihave Hreq : r ↦ ({ vr with ID' := i } : etcdserverpb.LeaseGrantRequest) $$ [stateQ TTLQ HI unknownFieldsQ sizeCacheQ]
  · iapply typedPointsto_combine _ _ _ hr
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  imod EtcdPb.leaseGrantReq_freeze r { vr with ID' := i } dur cuf hvu ⊤ $$ [Hreq HLU] with #HrF
  · iframe Hreq HLU
  ihave Hirr := irrReqOwn_lit «$a1_ptr» { EtcdPb.irrEmpty with leaseGrant := some ⟨vr.TTL', i, cuf⟩ } _ rq
    (irrRepr_of_none rfl rfl rfl rfl rfl rfl) rfl (by
      -- the id chosen when the request's is `0` adds at most 11 bytes
      have hv : varintSize (uint.nat i) ≤ 9 + 1 :=
        varintSize_le_of_lt128 9 _ (Nat.lt_of_lt_of_le (BitVec.isLt i) (by decide))
      irr_size (show EtcdPb.leaseGrantReqSize ⟨vr.TTL', i, cuf⟩ < 2 ^ 48 - 2 ^ 20 + 2 ^ 10 by
        unfold EtcdPb.leaseGrantReqSize EtcdPb.reqSizeMax at *
        dsimp only at *
        by_cases h1 : vr.TTL' = 0 <;> by_cases h2 : vr.ID' = 0 <;> by_cases h3 : i = 0 <;>
          simp only [h1, h2, h3, ite_true, ite_false] at hsz ⊢ <;> omega)) $$ [«$a1»]
  · iframe «$a1»
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [EtcdPb.irrOptsRo, EtcdPb.irrEmpty, EtcdPb.optRo]
    repeat (isplitr; · first | (ipureintro; trivial) | (iExactEq HrF; rfl))
    first | (ipureintro; trivial) | (iExactEq HrF; rfl)
  imod monoListLbOwn_nil (GF := GF) E.γs.slog with #HF0
  ihave #HF : srvApi.kvLogLb E.γs [] $$ []
  · iunfold srvApi.kvLogLb; iexact HF0
  cases hon : ρ.kv.au
  · -- auth off
    rw [hon] at hRR
    ihave #HtokR : □ (⌜false = true⌝ → auth.ctxToken (GoInterface.ok ctx1) tok) $$ []
    · iintro !> %h; cases h
    -- (#90, the deposited-update design) the client's update at the id the loop fixed, fired at the
    -- commit, its result left at a token; in the revocable mode the lease's deposited revocation
    imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
    iunfold leaseGrantPermitM at Hperm
    ispecialize Hperm $$ %i
    icases Hperm with ⟨Hau, Hdep⟩
    ihave Hdo : grantDepOwn ρ.kv rq $$ [Hdep]
    · by_cases hm : ρ.kv.lm = .revocable
      · have hr : rqRevGrantId ρ.kv.lm rq = some i := by
          unfold rqRevGrantId; rw [if_pos ⟨hm, Hk⟩]; rfl
        iapply (grantDepOwn_some ρ.kv rq i hr).2
        iapply Hdep; ipureintro; exact hm
      · iclear Hdep; iapply grantDepOwn_nonRev ρ.kv rq hm
    have hop : reqKVOp rq = some (.leaseGrant i vr.TTL') := by
      unfold reqKVOp; rw [Hk]; rfl
    imod Hcred with Hc
    imod kvResTok_alloc (GF := GF) with ⟨%γg, Htokg⟩
    wp_apply hRR ctx1 _ tok «$a1_ptr» rq
        (fun _ L => iprop(⌜cappedAt ρ.kv rq L⌝ ∨ (kvRes γc (Q i) (kvModelSt ρ.kv L) ∗
          grantOutK ρ.kv rq ((oτ0.getD 0 : Nat) : Rat) γg L))) iprop(True) [] rfl
        (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hlt Hrd Hc Hirr Hgo Hdo Hau] as %resp %err ⟨Hlt, Hrd, Hres⟩
    · iframe # Hlt Hrd Hc
      isplitl [Hirr]
      · iexact Hirr
      · isplit
        · itrivial
        iapply reqPropOkMC_intro
        iunfold reqPropOkM
        try dsimp only
        isplitr
        · iapply primaryStamp_other _ _ (by rw [Hgk.1]; decide)
        isplitl
        rotate_left
        · ipureintro; exact attrIdOk_of_kind _ rq (by rw [Hgk.1]; intro hk; cases hk)
        iexists (fun L => iprop(⌜cappedAt ρ.kv rq L⌝ ∨ (kvRes γc (Q i) (kvModelSt ρ.kv L) ∗
          grantOutK ρ.kv rq ((oτ0.getD 0 : Nat) : Rat) γg L)))
        isplitl
        · iunfold reqPropOk
          iright; iright; ileft
          iunfold reqPropOkL
          ileft
          iexists .leaseGrant i vr.TTL', Q i, γc, γg, ((oτ0.getD 0 : Nat) : Rat)
          iframe Hgo Hdo Hau
          isplitr
          rotate_left
          · iintro %_; iexact Hrt
          ipureintro; exact ⟨Or.inl Hgp, Hshape, hop, rfl⟩
        ipureintro; rfl
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, -, Hok, #HpAf, #HQq, -⟩ | ⟨%Hre, #HaE, -⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader rq hm := Hwire
      subst Hrq
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hst0, -, -, -, -, -, -, -, -, Hans, -⟩
      have Hk' : apply.dispatchKind (apply.withHeader rq hm) = .leaseGrant := by
        rw [← Hk]; rw [Hwire]; rfl
      iunfold grantAnsM at Hans
      rw [if_pos Hk']
      icases Hans with ⟨%Hap, Hans⟩
      -- (#89 piece E) a grant that succeeded was applied, so it was not capped at the commit
      have Hnc : ¬ cappedAt ρ.kv (apply.withHeader rq hm) Lq :=
        modelOutM_not_capped _ _ _ _ _ _ _ (fun h => by obtain ⟨_, _, h'⟩ := Hap; rw [h'] at h; cases h) Hst0.2.2.2.1
      have hlg' : (apply.withHeader rq hm).leaseGrant = some ⟨i, vr.TTL'⟩ := rfl
      iunfold apply.grantAnswer at Hans
      rw [hlg']
      icases Hans with ⟨%r', %Hresp, Hans⟩
      icases Hans with (⟨-, Hri, %gi, #Hgr⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      subst Hresp
      iunfold apply.grantRespIs at Hri
      icases Hri with ⟨%Hrn, #Hid', ⟨%t, #Ht, %Htt⟩, ⟨%e, #He⟩, ⟨%log, Hhdr⟩, #Hrpb⟩
      simp only at Htt
      rw [hmtE] at Htt
      iunfold apply.grantHdr at Hhdr
      icases Hhdr with ⟨Hown, %hh, %rv, #Hh, #Hrv, #Hic, #Hcok, %Hrvl, #Hhpb⟩
      wp_auto_lc 3
      -- (#90) the client's result, with its token
      icases HQq with (%Hcap | ⟨#HQq, #Hout⟩)
      · exact absurd Hcap Hnc
      imod kvRes_take γc (Q i) _ ⊤ CoPset.subseteq_top $$ HQq Htok Hlc1 with HQ
      -- (#90 S8c) the grant's promise
      imod (grantOut_mint ρ.raft ρ.kv rq i vr.TTL' t oτ0 γg Lq _
        (fun hrv => by unfold rqRevGrantId; rw [if_pos ⟨hrv, Hk⟩]; rfl) rfl Htt)
        $$ HkvI Hout Htokg Hlc2 Hlc3 Hid' Ht with Hgp
      imod grantReceipt_of_pub s E ρ false i vr.TTL' hm Lq hid (Int.le_trans Htt.1 Htt.2.1) Hnc
        $$ [$Hsrv $HpAf] with #Hreceipt
      iapply wp_notCrashed_acc _ _ rfl
      iintro Hnc
      imod Hobserve $$ %i %hfresh [] Hnc with ⟨Hnc, HG⟩
      · iexact Hreceipt
      imodintro
      isplitl [Hnc]
      · iexact Hnc
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hrd
      ileft
      isplitr
      · ipureintro
        refine ⟨rfl, ?_⟩
        exact Hrn
      isplitl [Hown]
      · iunfold leaseGrantedResp
        icases Hgr with ⟨%gl, #Hgl, #Hgreq⟩
        iexists i, t, e, gi, hh, rv
        iframe Hh Hrv Hown Hid' Ht He Hhpb Hrpb
        isplitr
        · ipureintro; intro h; subst h; simp at Hrvl; omega
        isplitr
        · iunfold srvRevLb
          iexists log
          iframe Hic Hcok
          ipureintro; omega
        isplitr
        · ipureintro; exact hid
        iexists gl
        iframe Hgl Hgreq
      isplitr
      · iexact Hae
      isplitr
      · iexact Hfr
      isplitl [HG]
      · iexists i; iframe Hid' HG
      isplitl [HQ]
      · iunfold leaseGrantResM
        iexists i, Lq
        iframe Hid' HQ
      iexact Hgp
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hlt Hrd
        iright
        iframe HaE
        ipureintro; exact ⟨rfl, Hne⟩
      · exact absurd rfl Hne
  · -- auth on (auth-lease S3b)
    rw [hon] at hRR
    ihave #HtokR : □ (⌜true = true⌝ → auth.ctxToken (GoInterface.ok ctx1) tok) $$ []
    · iintro !> -; iapply HtokE; ipureintro; first | rfl | exact hon
    -- (auth-lease S3b) the client's update at the id the loop fixed, fired at the commit
    imod kvResTok_alloc (GF := GF) with ⟨%γc, Htok⟩
    iunfold leaseGrantPermitM at Hperm
    icases Hperm with ⟨%Gc, #HGc, Hperm⟩
    iunfold leaseGrantPermitOn at Hperm
    ispecialize Hperm $$ %i
    imod Hcred with Hc
    imod kvResTok_alloc (GF := GF) with ⟨%γg, Htokg⟩
    ihave Hperm := leaseGrantPermit_reqPropOk ρ.raft ρ.kv Gc Gc i vr.TTL' Q γc γg ((oτ0.getD 0 : Nat) : Rat)
      (fun _ => BIBase.Entails.rfl) Hgp $$ [Hperm Hgo]
    · iframe Hperm Hgo
      iintro %_; iexact Hrt
    icases Hperm with ⟨%L₀, Hperm⟩
    wp_apply hRR ctx1 _ tok «$a1_ptr» rq (grantQhOn ρ.raft.raft.log ρ.kv i vr.TTL' γc γg ((oτ0.getD 0 : Nat) : Rat) Q L₀) iprop(True) [] rfl
        (apply.irrDepthOk_of_txnW_none rfl)
        $$ [Hlt Hrd Hc Hirr Hperm] as %resp %err ⟨Hlt, Hrd, Hres⟩
    · iframe # Hlt Hrd Hc
      isplitl [Hirr]
      · iexact Hirr
      · isplit
        · itrivial
        iapply reqPropOkMC_of_conv _ ρ.raft ρ.kv _ Gc
        iframe HGc Hperm
    (try wp_auto)
    icases Hres with (⟨%Herr, %hm, %rq', %Lq, %Hwire, -, Hok, #HpAf, #HQq, #Hhb⟩ | ⟨%Hre, #HaE, -⟩)
    · subst Herr
      have Hrq : rq' = apply.withHeader rq hm := Hwire
      subst Hrq
      iunfold appliedOkM at Hok
      icases Hok with ⟨%x, %x', %o, %skip, %Hst0, -, -, -, -, -, -, -, -, Hans, -⟩
      have Hk' : apply.dispatchKind (apply.withHeader rq hm) = .leaseGrant := by
        rw [← Hk]; rw [Hwire]; rfl
      iunfold grantAnsM at Hans
      rw [if_pos Hk']
      icases Hans with ⟨%Hap, Hans⟩
      -- (#89 piece E) a grant that succeeded was applied, so it was not capped at the commit
      have Hnc : ¬ cappedAt ρ.kv (apply.withHeader rq hm) Lq :=
        modelOutM_not_capped _ _ _ _ _ _ _ (fun h => by obtain ⟨_, _, h'⟩ := Hap; rw [h'] at h; cases h) Hst0.2.2.2.1
      have hlg' : (apply.withHeader rq hm).leaseGrant = some ⟨i, vr.TTL'⟩ := rfl
      iunfold apply.grantAnswer at Hans
      rw [hlg']
      icases Hans with ⟨%r', %Hresp, Hans⟩
      icases Hans with (⟨-, Hri, %gi, #Hgr⟩ | ⟨%Hne, -⟩)
      rotate_left
      · exact absurd rfl Hne
      subst Hresp
      iunfold apply.grantRespIs at Hri
      icases Hri with ⟨%Hrn, #Hid', ⟨%t, #Ht, %Htt⟩, ⟨%e, #He⟩, ⟨%log, Hhdr⟩, #Hrpb⟩
      simp only at Htt
      rw [hmtE] at Htt
      iunfold apply.grantHdr at Hhdr
      icases Hhdr with ⟨Hown, %hh, %rv, #Hh, #Hrv, #Hic, #Hcok, %Hrvl, #Hhpb⟩
      wp_auto_lc 3
      -- the client's result: a grant is always granted
      iunfold grantQhOn at HQq
      iunfold grantedRes at HQq
      iunfold grantOutCap at HQq
      icases HQq with ⟨(⟨-, #HQr⟩ | ⟨%Hng, -⟩ | %Hcap), (%Hcap2 | #Hout)⟩
      · exact absurd Hcap2 Hnc
      rotate_left
      · exact absurd (grantedAt_grant _ _ _ Hk') Hng
      · exact absurd (grantedAt_grant _ _ _ Hk') Hng
      · exact absurd Hcap Hnc
      · exact absurd Hcap Hnc
      imod kvRes_take γc (Q i) _ ⊤ CoPset.subseteq_top $$ HQr Htok Hlc1 with HQ
      -- (#90 S8c) the grant's promise
      imod (grantOut_mint ρ.raft ρ.kv (apply.withHeader rq hm) i vr.TTL' t oτ0 γg Lq _
        (fun hrv => by unfold rqRevGrantId; rw [if_pos ⟨hrv, Hk'⟩]; rfl) hlg' Htt)
        $$ HkvI Hout Htokg Hlc2 Hlc3 Hid' Ht with Hgp
      imod grantReceipt_of_pub s E ρ true i vr.TTL' hm Lq hid (Int.le_trans Htt.1 Htt.2.1) Hnc
        $$ [$Hsrv $HpAf] with #Hreceipt
      iapply wp_notCrashed_acc _ _ rfl
      iintro Hnc
      imod Hobserve $$ %i %hfresh [] Hnc with ⟨Hnc, HG⟩
      · iexact Hreceipt
      imodintro
      isplitl [Hnc]
      · iexact Hnc
      (try wp_auto)
      wp_apply HEnd
      (try wp_auto)
      iapply HΦ
      iframe Hlt Hrd
      ileft
      isplitr
      · ipureintro
        refine ⟨rfl, ?_⟩
        exact Hrn
      isplitl [Hown]
      · iunfold leaseGrantedResp
        icases Hgr with ⟨%gl, #Hgl, #Hgreq⟩
        iexists i, t, e, gi, hh, rv
        iframe Hh Hrv Hown Hid' Ht He Hhpb Hrpb
        isplitr
        · ipureintro; intro h; subst h; simp at Hrvl; omega
        isplitr
        · iunfold srvRevLb
          iexists log
          iframe Hic Hcok
          ipureintro; omega
        isplitr
        · ipureintro; exact hid
        iexists gl
        iframe Hgl Hgreq
      isplitr
      · iexact Hae
      isplitr
      · iexact Hfr
      isplitl [HG]
      · iexists i; iframe Hid' HG
      isplitl [HQ]
      · iunfold leaseGrantResM
        iexists i, hm, Lq
        iframe Hid' HpAf HQ
        iexact Hhb
      iexact Hgp
    · obtain ⟨rfl, Hne⟩ := Hre
      (try wp_auto)
      rcases err with ei | _
      · (try wp_auto)
        wp_apply HEnd
        (try wp_auto)
        iapply HΦ
        iframe Hlt Hrd
        iright
        iframe HaE
        ipureintro; exact ⟨rfl, Hne⟩
      · exact absurd rfl Hne

theorem EtcdServer.LeaseGrant.wp_proof
    (hNext : idutil.Generator.Next.spec (GF := GF) (hG := hG))
    (hAuth : EtcdServer.requireAuthInfo.specC (GF := GF) (hG := hG))
    (hRR0 : EtcdServer.raftRequest.spec (GF := GF) (hG := hG))
    (hTTL : LeaseGrantRequest.GetTTL.spec (GF := GF) (hG := hG))
    (hTS : traceutil.Tracer.Start.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG))
    (hI64 : «attribute».Int64.spec (GF := GF) (hG := hG)) :
    EtcdServer.LeaseGrant.spec (GF := GF) (hG := hG) := by
  intro s E ρ ctx cd tok r vr.TTL' id0 Q n oτ0
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  wp_apply (EtcdServer.LeaseGrant.wp_proofAt (fun _ _ => iprop(True))
    hNext hAuth hRR0 hTTL hTS hWA hI64 s E ρ ctx cd tok r vr.TTL' id0 Q n oτ0)
    $$ [H] as %resp %err ⟨Hlt, Hrd, Hres⟩
  · icases H with ⟨Ha, Hb, Hc, Hd, He, Hf, Hg, Hh, Hi, Hj, Hk, Hl, Hm, Hn, Ho, Hp⟩
    iframe # Ha Hb Hc Hd He Hf Hg Hh Hi Hj Hk Hl Hm Hn Ho Hp
    iunfold grantObserve
    iexists []
    isplitr
    · ileft; ipureintro; rfl
    iintro !> %id - - Hnc
    imodintro; iframe Hnc
  iapply HΦ
  iframe Hlt Hrd
  icases Hres with (⟨Ha, Hb, Hc, Hd, -, He, Hf⟩ | Herr)
  · ileft; iframe Ha Hb Hc Hd He Hf
  · iright; iexact Herr

end proof

end EtcdGrove
end Perennial
