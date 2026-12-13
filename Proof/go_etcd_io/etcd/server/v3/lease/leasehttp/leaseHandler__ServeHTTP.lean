/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/leaseHandler__ServeHTTP.lean`. Lean-first
(#85, 2026-12-04). Takes the net/http boundary's specs (`MaxBytesReader_spec`, `ReqBodyClose_spec`,
`bodyRead_spec`'s typed errors: #85 R4, pending approval; `ReqContextCtx_spec`, lease timing S5: `r.Context()` a context, interim axiom `http.ReqContext_isContext_interim`) as callee
hypotheses. (lease timing S5, 2026-12-06) The handler calls its `renew` and `timeToLive` functions
(`renewFnOk`, `ttlFnOk`) where it called the lessor: the time-to-live response's freezes and size bound moved
to `TtlResp.lean`, for the server's `leaseTimeToLiveAsPrimary`, which builds it now.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.leaseHandler__ServeHTTP
public import Spec.errors.Is
public import Spec.io.ReadAllScratch
public import Spec.google_golang_org.protobuf.proto.UnmarshalPb
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse
public import Perennial.Spec.errors.AsType
public import Perennial.Proof.fmt.Results
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease.leasehttp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

/-- **The handler's keep-alive response, frozen** (`&pb.LeaseKeepAliveResponse{ID: id, TTL: ttl}`, its
`Header` and unknown fields nil): `proto.Marshal`'s argument. -/
theorem leasehttp.keepAliveResp_freeze (l : Loc) (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse)
    (E : CoPset) (hH : v.Header' = null) (hU : v.unknownFields' = slice.nil) :
    (l ↦ v : IProp GF) ⊢ |={E}=> EtcdPb.leaseKeepAliveRespRoC l ⟨none, v.ID', v.TTL', []⟩ := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, Header, ID, TTL, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #Header
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #ID
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TTL with #TTL
  imodintro
  unfold EtcdPb.leaseKeepAliveRespRoC EtcdPb.leaseKeepAliveRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists v.Header'
    iframe Header ID TTL
    simp only [EtcdPb.optHdr]
    ipureintro; exact hH
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

/-- The keep-alive response's size: at most two varints (`proto.Marshal`'s bound). -/
theorem leasehttp.keepAliveResp_size (x t : w64) :
    EtcdPb.leaseKeepAliveRespSize ⟨none, x, t, []⟩ < 2 ^ 48 := by
  have hv : ∀ y : w64, EtcdPb.varSize y ≤ 11 := fun y => by
    unfold EtcdPb.varSize
    split
    · omega
    · have h1 : uint.nat y < 2 ^ 64 := by unfold uint.nat; word
      have := varintSize_le_of_lt128 9 (uint.nat y)
        (Nat.lt_of_lt_of_le h1 (by decide))
      omega
  unfold EtcdPb.leaseKeepAliveRespSize
  simp only [Option.map_none, EtcdPb.optLenSize, List.length_nil]
  have := hv x; have := hv t
  omega

/-- **The handler's internal response, frozen** (`&leasepb.LeaseInternalResponse{LeaseTimeToLiveResponse:
...}`, its time-to-live response frozen first): `proto.Marshal`'s argument. -/
theorem leasehttp.intResp_freeze (l p : Loc) (o : EtcdPb.LeaseTTLRespC)
    (v : go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse) (E : CoPset)
    (hP : v.LeaseTimeToLiveResponse' = p) (hU : v.unknownFields' = slice.nil) :
    (l ↦ v ∗ EtcdPb.leaseTTLRespRoC p o : IProp GF) ⊢
      |={E}=> EtcdPb.leaseIntRespRoC l ⟨some o, []⟩ := by
  iintro ⟨Hl, #Ho⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, LTR, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LTR with #LTR
  imodintro
  unfold EtcdPb.leaseIntRespRoC EtcdPb.leaseIntRespSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists v.LeaseTimeToLiveResponse'
    iframe LTR
    rw [hP]; simp only [EtcdPb.optTtlResp]; iexact Ho
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

set_option maxHeartbeats 4000000 in
theorem leasehttp.leaseHandler.ServeHTTP.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hRespHeader : http.RespHeader_spec (GF := GF))
    (hHeaderSet : http.HeaderSet_spec (GF := GF))
    (hError : ∀ H : http.HttpNet GF, http.Error_spec H)
    (hWrite : ∀ H : http.HttpNet GF, http.respWrite_spec H)
    (hBodyRead : http.bodyRead_spec (GF := GF))
    (hMBR : http.MaxBytesReader_spec (GF := GF))
    (hClose : http.ReqBodyClose_spec (GF := GF))
    (hRA : io.ReadAllScratch.spec (GF := GF) (hG := hG))
    (hAsType : errors.AsType.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hUnm : proto.UnmarshalPb.spec (GF := GF) (hG := hG))
    (hMar : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hKAq : PbCodecOk (EtcdPb.pbLeaseKeepAliveReqC (GF := GF)))
    (hKAp : PbCodecOk (EtcdPb.pbLeaseKeepAliveRespC (GF := GF)))
    (hKIq : PbCodecOk (EtcdPb.pbLeaseIntReqC (GF := GF)))
    (hKIp : PbCodecOk (EtcdPb.pbLeaseIntRespC (GF := GF)))
    (hCtx : http.ReqContextCtx_spec (GF := GF)) :
    leasehttp.leaseHandler.ServeHTTP.spec (GF := GF) (hG := hG) := by
  intro X rp nf gw H a h wi r R γk rd Hhost Hpath Hproto
  iintro #Hpkg #Hh #HR #Hrq Hbody Hw Hhd %hfl Htok
  iunfold leasehttp.leaseHandlerOk at Hh
  icases Hh with ⟨%hv, #Hhv, #Hwc, #Hrf, #Htf⟩
  rw [method_unfold (t := go.GoType.PointerType leaseHandler.ty) (m := go!"ServeHTTP")]
  -- (2026-12-07) the request's resource comes under a later (what the peer mux can lend): the call's
  -- first step strips it
  wp_pure_lc Hlc
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc Htok with Htok
  wp_pures
  ihave #HR0 := HR
  iunfold http.reqAt at HR
  icases HR with ⟨#HMeth, ⟨%u, #HU, #HUP⟩, -, -, #HB, %Hrdnn, -⟩
  iStructNamed Hhv
  wp_auto
  wp_apply wp_with_defer as %defer defer
  -- (#90 R2, lease handler) the error statuses but `404` are answers at any body (`leaseProtoOkNF`); a `404` is
  -- one off the keep-alive path, and on it only with the not-found evidence (`H404` below)
  have Hresp : ∀ st w, st ∈ [W64 400, W64 405, W64 408, W64 413, W64 500] → ⊢ (H.proto a).resp R γk st w :=
    fun st w hst => (Hproto R Hpath).2.1 γk st w
      (by
        simp only [List.mem_cons] at hst
        simp only [leasehttp.leaseErrStatuses, List.mem_cons]
        rcases hst with h | h | h | h | h | h <;> simp_all)
      (fun h4 => absurd (h4 ▸ hst) (by decide))
  have Hresp404 : ∀ w, R.path ≠ go!"/leases" → ⊢ (H.proto a).resp R γk (W64 404) w :=
    fun w hne => (Hproto R Hpath).2.1 γk (W64 404) w (by simp [leasehttp.leaseErrStatuses]) (fun _ => hne)
  have Hrh0 : (H.proto a).rhdr R [] := (Hproto R Hpath).2.2.2.2.1
  cases rd with
  | nil => exact absurd rfl Hrdnn
  | ok ri =>
  wp_if_destruct
  · -- a `POST`: `defer r.Body.Close()`, then the body, read whole through `MaxBytesReader`
    ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
    · iPkgInit
    ihave #Heof0 := io.eof_of_init $$ Hio
    iunfold errors.newVar at Heof0
    icases Heof0 with ⟨%xe, #Heof, -⟩
    -- (lease 7(b)) the body's reader at the error predicate with `EOF` only at the whole body
    ihave #Hrk := http.bodyReader_readerOkUntilEOF hBodyRead ri R
      (interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe) $$ [Heof]
    · unfold http.ioEOF; iexact Heof
    ihave #Hro := http.readerOkUntil_mono io.keepOut io.scratchOut _ _ _ _ io.keepOut_scratchOut $$ Hrk
    wp_apply hMBR (GoInterface.ok wi) ri (http.bodyReader (GoInterface.ok ri) R)
        (fun r => iprop(http.bodyReader (GoInterface.ok ri) R r ∨ http.bodyFailed (GoInterface.ok ri) R r))
        (fun r e => iprop(http.mbErrTree e ∗
          ⌜e = interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe → r = R.body⌝))
        (W64 65536) [] $$ [$Hro $Hbody $Hhd]
      as %lr ⟨%S', %HS'b, #Hlr, HS', #Hback⟩
    · iintro !> %r0 %e0 ⟨He, -⟩; iexact He
    have hbnd : ∀ r', S' r' ⊢ ⌜r'.length < 2 ^ 60⌝ := fun r' =>
      (HS'b r').trans (pure_mono (fun h => by
        have : sint.nat (W64 65536) = 65536 := rfl
        omega))
    wp_apply hRA lr S' _ [] _ hbnd $$ [$HS'] as %sl %err ⟨%ys, Hsl, HS', Hres⟩
    · iframe #
    -- the body's reader and the header map back (`Connection: close` set if the limit was hit)
    ihave ⟨%r', %hs', %Hpre', Hbody, Hhd, %Hhs'⟩ := Hback $$ HS'
    -- (the body's reader, or failed after a `Read`: what `Close` takes)
    ihave Hbody : iprop(http.bodyReader (GoInterface.ok ri) R r' ∨
        http.bodyFailed (GoInterface.ok ri) R r') $$ [Hbody]
    · icases Hbody with (Hb | Hb)
      · ileft; iexact Hb
      · iexact Hb
    have Hrdy : (H.proto a).rhdr R hs' ∧ http.respHdrsOk hs' := by
      rcases Hhs' with rfl | rfl
      · exact ⟨Hrh0, http.respHdrsOk_nil⟩
      · refine ⟨(Hproto R Hpath).2.2.2.2.2.2.1 _ Hrh0, ?_⟩
        exact http.respHdrsOk_hdrSet _ _ _ http.respHdrsOk_nil (by decide) (by decide)
    icases Hres with (⟨%Herr, #HEe⟩ | ⟨%Herr, #HEe⟩)
    -- (lease 7(b)) read whole (`EOF`): the bytes are the body
    all_goals icases HEe with ⟨#HEe, #HEof⟩
    · -- the body read whole: the `switch` on the path
      subst Herr
      ihave Hlh : (go_etcd_io.etcd.server.v3.lease.leasehttp.leasehttpInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Hpkg
      icases Hlh with ⟨#HLP, #HLIP, ⟨%dT, #HdT⟩, #HErrT⟩
      wp_auto
      wp_if_destruct
      · -- `LeasePrefix`: a keep-alive
        ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
        · iPkgInit
        -- `proto.Unmarshal(b, &lreq)`
        have hU := hUnm EtcdPb.pbLeaseKeepAliveReqC hKAq sl ys (DFrac.own 1) lreq_ptr
        simp only [EtcdPb.pbLeaseKeepAliveReqC_ty, EtcdPb.pbLeaseKeepAliveReqC_blank] at hU
        wp_apply hU $$ [$Hsl $lreq] as %uerr ⟨Hsl, -, Hdec⟩
        cases uerr with
        | ok ue =>
          -- not a request: `400`
          wp_auto
          wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists hs'; iframe; ipureintro; exact Hrdy
          try wp_auto
          wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
          iframe Htok
          unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        | nil =>
        ihave ⟨%c, Hc, %Hcw⟩ := Hdec $$ %rfl
        -- `select { case <-h.waitch(): case <-time.After(applyTimeout): 408 }`
        iunfold leasehttp.waitchOk at Hwc
        wp_auto_lc 2
        wp_apply Hwc as %wch ⟨%Qw, #Hwch⟩
        icases leasehttp.waitBcast_receive _ _ $$ Hwch with ⟨%γw, #Hwc1, #Hwr⟩
        try wp_auto
        wp_apply (time.After.spec_pkgInit time.wp_After _) as %tch %γa #Htch
        try wp_auto
        wp_apply_core chan.wp_select_blocking
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, wch, γw
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hwc1
          iapply Hwr
          iintro -
          -- `ttl, rerr := h.renew(r.Context(), lease.LeaseID(lreq.ID))`
          ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
          · iPkgInit
          ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
          · iapply isPkgInit_access $$ Plz
          icases Hli with ⟨#HNF, -, -, -, -, -, -, -, -, -, -⟩
          iunfold EtcdPb.leaseKeepAliveReqOwnC at Hc
          iunfold EtcdPb.leaseKeepAliveReqOwnAt at Hc
          icases Hc with ⟨%sc, %qv, Hq, HqV, %Hsc⟩
          iunfold EtcdPb.leaseKeepAliveReqOwnV at HqV
          icases HqV with ⟨-, %Hqv⟩
          iStructNamed Hq
          wp_auto
          wp_apply hCtx r R (GoInterface.ok ri) $$ [$HR0] as %ctx #Hctx
          try wp_auto
          -- (#90 R2 texts 3+4) the request's send time, from `a`'s protocol (`leaseProtoOk`'s keep-alive clause)
          have hmP : R.meth = go!"POST" := by assumption
          have hpL : R.path = go!"/leases" := by first | assumption | exact Eq.symm ‹_›
          -- (#90 R2, lease handler) and the grant witness `og`, whose id is the body's (`leaseProtoOkNF`)
          ihave ⟨%oτ0, %og, #Hlb, %Hbt, #Hgw, #Hfin, #H404⟩ := (Hproto R Hpath).2.2.1 γk hmP hpL $$ Hrq
          -- the body read whole (`EOF`): a witness's id is the decoded request's
          ihave ⟨-, %Hwhole⟩ := HEof $$ %(interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe) [] %rfl
          · unfold http.ioEOF; iexact Heof
          have hid : ∀ i, og = some i → i = qv.ID' := by
            intro i hi
            have hys : ys = R.body := by simpa using Hwhole
            obtain ⟨-, -, -, huniq⟩ := Hcw
            have hcc : c = ⟨i, []⟩ :=
              huniq ⟨i, []⟩ trivial ((EtcdPb.pbLeaseKeepAliveReqC_ufValid _).2 (ufWire_nil _))
                (by rw [hys, Hbt i hi]; rfl)
            rw [Hqv.1, hcc]
          iunfold leasehttp.renewFnOk at Hrf
          wp_apply Hrf $$ %ctx %(qv.ID') %oτ0 %(og.isSome) [$Htok] as %ttl %rerr ⟨Htok, #Hre, Hprm, Hnfe⟩
          · iframe #
            imodintro
            iintro %hs
            obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
            rw [← hid i hi]
            iapply Hgw $$ %i %hi
          -- its error: `nil`, or one with an `Error()` and an error tree (`handlerErrOk`)
          iunfold leasehttp.handlerErrOk at Hre
          icases Hre with (%Hn | ⟨%e, %He, #Hm, #Htree⟩)
          · subst Hn
            ihave ⟨%Hpos, #Hprm⟩ := Hprm $$ %rfl
            wp_auto
            -- `proto.Marshal(&pb.LeaseKeepAliveResponse{ID: lreq.ID, TTL: ttl})`
            imod leasehttp.keepAliveResp_freeze _ _ ⊤ rfl rfl $$ «$r0» with #Hro'
            -- (#90 R2 (D)(a)) its unknown fields valid, which `leaseKABodyOk` states
            ihave %Hufv := EtcdPb.leaseKeepAliveRespRoC_valid _ _ $$ Hro'
            have hM := hMar EtcdPb.pbLeaseKeepAliveRespC hKAp «$r0_ptr» ⟨none, qv.ID', ttl, []⟩ trivial
              (leasehttp.keepAliveResp_size _ _)
            simp only [EtcdPb.pbLeaseKeepAliveRespC_ty, EtcdPb.pbLeaseKeepAliveRespC_roC] at hM
            wp_apply hM $$ [] as %d ⟨Hd, -, -⟩
            · iframe #
            try wp_auto
            -- `w.Header().Set("Content-Type", "application/protobuf")`, then `w.Write(v)`
            ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
            · iPkgInit
            wp_apply hRespHeader (GoInterface.ok wi) wi hs' rfl $$ [$Hhd] as %hm ⟨Hhm, Hhback⟩
            try wp_auto
            wp_apply hHeaderSet hm hs' _ _ $$ [$Hhm] as Hhm
            ihave Hhd := Hhback $$ Hhm
            try wp_auto
            wp_apply hWrite H _ wi a R γk none [] d _ _ rfl $$ [$Hw $Hd Hhd] as %n %werr ⟨%k, Hd, Hw, -, -⟩
            · isplitr
              · -- a `200` at `LeasePrefix` whose body is the encoded response (`leaseKABodyOk`)
                imodintro; simp only [Option.getD_none, List.nil_append]
                rw [show pbEncC (EtcdPb.pbLeaseKeepAliveRespC (GF := GF)) ⟨none, qv.ID', ttl, []⟩ =
                  EtcdPb.leaseKeepAliveRespEnc ⟨none, qv.ID', ttl, []⟩ from rfl]
                iapply Hfin $$ %(⟨none, qv.ID', ttl, []⟩ : EtcdPb.LeaseKeepAliveRespC)
                · ipureintro
                  exact ⟨Hufv, Nat.lt_trans (leasehttp.keepAliveResp_size _ _) (by decide), Hpos⟩
                · iexact Hprm
              simp only [http.hdrsReady]
              iexists _; iframe; ipureintro
              exact ⟨(Hproto R Hpath).2.2.2.2.2.1 _ _ Hrdy.1,
                http.respHdrsOk_hdrSet _ _ _ Hrdy.2 (by decide) (by decide)⟩
            try wp_auto
            wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
            iframe Htok
            unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          · -- `errors.Is(rerr, lease.ErrLeaseNotFound)`: `404`, else `400`, each with `rerr.Error()`
            subst He
            iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNF
            icases HNF with ⟨%eNF, #HeNF, %HpNF, -⟩
            ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
            · iPkgInit
            have Htgt : ∀ tii, GoInterface.ok eNF = GoInterface.ok tii →
                _root_.Perennial.errors.IsPointerError tii := fun tii h => by cases h; exact HpNF.1
            -- (#90 R2, lease handler) `renew`'s error: not `ErrLeaseNotFound` (`errors.Is` is `false`), or with the
            -- not-found evidence at the witness
            icases Hnfe $$ %(fun h => by cases h) with (#Hnl | #Hnf)
            · -- not `ErrLeaseNotFound`: `errors.Is` is `false`, `400`
              iunfold leasehttp.notLeaseNotFound at Hnl
              ihave #Hnm := Hnl $$ %eNF HeNF
              iunfold errors.noMatchTree at Hnm
              icases Hnm with ⟨%S, %M, #Ht, %HS, -⟩
              wp_auto
              wp_apply hIs S M (GoInterface.ok e) (GoInterface.ok eNF) Htgt HS.2.1 $$ [] as %bis ⟨-, -, %Hb⟩
              · iframe #
                ipureintro; exact HS.1
              have hb : bis = false := by
                cases bis
                · rfl
                · exfalso
                  obtain ⟨ii, hS, hii⟩ := Hb eNF rfl HpNF.1 (fun h => by cases h) rfl
                  obtain ⟨hne, hM⟩ := HS.2.2 ii hS
                  rcases hii with h | h
                  · exact hne h
                  · exact hM h
              subst hb
              try wp_auto
              wp_apply Hm as %msg
              wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
              · isplitr
                · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
                isplitr
                · ipureintro; decide
                simp only [http.hdrsReady]
                iexists hs'; iframe; ipureintro; exact Hrdy
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
            iunfold http.errTreeOk at Htree
            ihave ⟨%S, %M, %HS, #Ht⟩ := Htree $$ %(GoInterface.ok eNF) %Htgt
            wp_auto
            wp_apply hIs S M (GoInterface.ok e) (GoInterface.ok eNF) Htgt HS.2 $$ [] as %bis -
            · iframe #
              ipureintro; exact HS.1
            wp_if_destruct
            · -- not `ErrLeaseNotFound`: `400`
              try wp_auto
              wp_apply Hm as %msg
              wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
              · isplitr
                · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
                isplitr
                · ipureintro; decide
                simp only [http.hdrsReady]
                iexists hs'; iframe; ipureintro; exact Hrdy
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
            · -- `ErrLeaseNotFound`: `404`, an answer with the not-found evidence at the witness's id
              try wp_auto
              wp_apply Hm as %msg
              wp_apply hError H _ a R γk _ (W64 404) $$ [$Hw Hhd] as Hw
              · isplitr
                · imodintro
                  ihave #Hev : □ (∀ i : w64, ⌜og = some i⌝ -∗ nf i) $$ []
                  · imodintro
                    iintro %i %h
                    rw [hid i h]
                    iapply Hnf
                    ipureintro; simp [h]
                  ihave H404w := H404 $$ Hev %(msg ++ [W8 10])
                  iexact H404w
                isplitr
                · ipureintro; decide
                simp only [http.hdrsReady]
                iexists hs'; iframe; ipureintro; exact Hrdy
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.blockingClausePre]
          iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance,
            tch, γa
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply is_bag_is_chan $$ Htch
          iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htch
          inext
          iintro %t -
          -- `http.Error(w, ErrLeaseHTTPTimeout.Error(), 408)`
          iunfold errorsNewVar at HErrT
          icases HErrT with ⟨⟨%xT, #HxT, #HET⟩, -⟩
          wp_auto
          wp_apply HET
          wp_apply hError H _ a R γk _ (W64 408) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists hs'; iframe; ipureintro; exact Hrdy
          try wp_auto
          wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
          iframe Htok
          unfold http.handlerDone; ileft; iexists _, _; iexact Hw
        iapply BigAndL.bigAndL_nil.2
        itrivial
      · wp_if_destruct
        · -- `LeaseInternalPrefix`: a time-to-live
          ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
          · iPkgInit
          -- `proto.Unmarshal(b, &lreq)`
          have hU := hUnm EtcdPb.pbLeaseIntReqC hKIq sl ys (DFrac.own 1) lreq_ptr
          simp only [EtcdPb.pbLeaseIntReqC_ty, EtcdPb.pbLeaseIntReqC_blank] at hU
          wp_apply hU $$ [$Hsl $lreq] as %uerr ⟨Hsl, -, Hdec⟩
          cases uerr with
          | ok ue =>
            -- not a request: `400`
            wp_auto
            wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
            · isplitr
              · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
              isplitr
              · ipureintro; decide
              simp only [http.hdrsReady]
              iexists hs'; iframe; ipureintro; exact Hrdy
            try wp_auto
            wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
            iframe Htok
            unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          | nil =>
          ihave ⟨%c, Hc, %Hcw⟩ := Hdec $$ %rfl
          -- `select { case <-h.waitch(): case <-time.After(applyTimeout): 408 }`
          iunfold leasehttp.waitchOk at Hwc
          wp_auto_lc 2
          wp_apply Hwc as %wch ⟨%Qw, #Hwch⟩
          icases leasehttp.waitBcast_receive _ _ $$ Hwch with ⟨%γw, #Hwc1, #Hwr⟩
          try wp_auto
          wp_apply (time.After.spec_pkgInit time.wp_After _) as %tch %γa #Htch
          try wp_auto
          wp_apply_core chan.wp_select_blocking
          iapply BigAndL.bigAndL_cons.2
          isplit
          · simp only [chan.blockingClausePre]
            iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, wch, γw
            isplitr
            · ipureintro; rfl
            isplitr
            · iexact Hwc1
            iapply Hwr
            iintro -
            iunfold EtcdPb.leaseIntReqOwnC at Hc
            iunfold EtcdPb.leaseIntReqOwnP at Hc
            icases Hc with ⟨%sc, %ph, %qv, Hq, %Hqv, #Hopt, -⟩
            cases hreq : c.ttlReq with
            | none =>
              -- (lease 7(b)) unreachable: the body is the request's (`EOF` at the whole body), which `a`'s protocol
              -- gives a time-to-live request (`leaseProtoOk`'s request clause, `□ req`), and decoding gives it back
              -- the bytes read are the body (`EOF` from the body's reader, through `MaxBytesReader`)
              ihave ⟨-, %Hwhole⟩ := HEof $$ %(interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe) [] %rfl
              · unfold http.ioEOF; iexact Heof
              -- the request knowledge of `a`'s protocol: a time-to-live request in the body
              ihave %Hlr := (Hproto R Hpath).2.2.2.2.2.2.2 γk $$ Hrq
              exfalso
              have hys : ys = R.body := by simpa using Hwhole
              have hm : R.meth = go!"POST" := by assumption
              obtain ⟨c', hc', hu', hs'⟩ := Hlr ⟨hm, by assumption⟩
              obtain ⟨-, -, -, huniq⟩ := Hcw
              have hcc : c = c' :=
                huniq c' trivial ((EtcdPb.pbLeaseIntReqC_ufValid c').2 hu') (by rw [hys, hc']; rfl)
              rw [hcc] at hreq
              rw [hreq] at hs'
              exact absurd hs' (by decide)
            | some o =>
            iunfold EtcdPb.optTtlReq at Hopt
            iunfold EtcdPb.leaseTTLReqRoC at Hopt
            icases Hopt with ⟨%Hphn, #Hcells, -, -⟩
            iunfold EtcdPb.leaseTTLReqCells at Hcells
            iunfold EtcdPb.leaseTTLReqFields at Hcells
            icases Hcells with ⟨#HoID, #HoKeys⟩
            iStructNamed Hq
            obtain ⟨Hph, -, -⟩ := Hqv
            rw [Hph]
            ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
            · iPkgInit
            ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
            · iapply isPkgInit_access $$ Plz
            icases Hli with ⟨#HNF, -, -, -, -, -, -, -, -, -, -⟩
            -- `ttlResp, terr := h.timeToLive(r.Context(), &pb.LeaseTimeToLiveRequest{ID: ..., Keys: ...})`
            wp_auto
            wp_apply hCtx r R (GoInterface.ok ri) $$ [$HR0] as %ctx #Hctx
            try wp_auto
            iunfold leasehttp.ttlFnOk at Htf
            wp_apply Htf $$ [$Htok $«$a1»] as %tr %terr ⟨Htok, Hres⟩
            · iframe #
            icases Hres with (⟨%Hn, %cr, #Hto, %Hcr⟩ | ⟨%Hn, #Hre⟩)
            · -- the response: `proto.Marshal(&leasepb.LeaseInternalResponse{LeaseTimeToLiveResponse: ttlResp})`
              subst Hn
              wp_auto
              obtain ⟨⟨hd, hhd⟩, hsz⟩ := Hcr
              imod leasehttp.intResp_freeze _ _ _ _ ⊤ rfl rfl $$ [$«$r0» $Hto] with #Hro'
              -- (T5(b), 2026-12-05) its unknown fields valid, which `leaseTTLBodyOk` states
              ihave %Hufv := EtcdPb.leaseIntRespRoC_valid _ _ $$ Hro'
              have hM := hMar EtcdPb.pbLeaseIntRespC hKIp «$r0_ptr» _ trivial hsz
              simp only [EtcdPb.pbLeaseIntRespC_ty, EtcdPb.pbLeaseIntRespC_roC] at hM
              wp_apply hM $$ [] as %d ⟨Hd, -, -⟩
              · iframe #
              try wp_auto
              -- `w.Header().Set("Content-Type", "application/protobuf")`, then `w.Write(v)`
              ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
              · iPkgInit
              wp_apply hRespHeader (GoInterface.ok wi) wi hs' rfl $$ [$Hhd] as %hm ⟨Hhm, Hhback⟩
              try wp_auto
              wp_apply hHeaderSet hm hs' _ _ $$ [$Hhm] as Hhm
              ihave Hhd := Hhback $$ Hhm
              try wp_auto
              wp_apply hWrite H _ wi a R γk none [] d _ _ rfl $$ [$Hw $Hd Hhd] as %n %werr ⟨%k, Hd, Hw, -, -⟩
              · isplitr
                · -- a `200` whose body is the encoded response, its time-to-live response and header set
                  imodintro; simp only [Option.getD_none, List.nil_append]; iapply (Hproto R Hpath).2.2.2.1
                  all_goals first | assumption | exact Eq.symm ‹_› | exact ⟨_, rfl, Hufv, _, _, rfl, hhd⟩
                simp only [http.hdrsReady]
                iexists _; iframe; ipureintro
                exact ⟨(Hproto R Hpath).2.2.2.2.2.1 _ _ Hrdy.1,
                  http.respHdrsOk_hdrSet _ _ _ Hrdy.2 (by decide) (by decide)⟩
              try wp_auto
              wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
              iframe Htok
              unfold http.handlerDone; ileft; iexists _, _; iexact Hw
            · -- an error: `errors.Is(terr, lease.ErrLeaseNotFound)`: `404`, else `500`, each with `terr.Error()`
              iunfold leasehttp.handlerErrOk at Hre
              icases Hre with (%Hn' | ⟨%e, %He, #Hm, #Htree⟩)
              · exact absurd Hn' Hn
              subst He
              iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNF
              icases HNF with ⟨%eNF, #HeNF, %HpNF, -⟩
              ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
              · iPkgInit
              have Htgt : ∀ tii, GoInterface.ok eNF = GoInterface.ok tii →
                  _root_.Perennial.errors.IsPointerError tii := fun tii h => by cases h; exact HpNF.1
              iunfold http.errTreeOk at Htree
              ihave ⟨%S, %M, %HS, #Ht⟩ := Htree $$ %(GoInterface.ok eNF) %Htgt
              wp_auto
              wp_apply hIs S M (GoInterface.ok e) (GoInterface.ok eNF) Htgt HS.2 $$ [] as %bis -
              · iframe #
                ipureintro; exact HS.1
              wp_if_destruct
              · -- not `ErrLeaseNotFound`: `500`
                try wp_auto
                wp_apply Hm as %msg
                wp_apply hError H _ a R γk _ (W64 500) $$ [$Hw Hhd] as Hw
                · isplitr
                  · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
                  isplitr
                  · ipureintro; decide
                  simp only [http.hdrsReady]
                  iexists hs'; iframe; ipureintro; exact Hrdy
                try wp_auto
                wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
                iframe Htok
                unfold http.handlerDone; ileft; iexists _, _; iexact Hw
              · -- `ErrLeaseNotFound`: `404`
                try wp_auto
                wp_apply Hm as %msg
                wp_apply hError H _ a R γk _ (W64 404) $$ [$Hw Hhd] as Hw
                · isplitr
                  · imodintro
                    iapply (Hresp404 _ (by
                      intro h
                      first
                      | exact absurd h ‹_›
                      | exact absurd h.symm ‹_›
                      | simp_all))
                  isplitr
                  · ipureintro; decide
                  simp only [http.hdrsReady]
                  iexists hs'; iframe; ipureintro; exact Hrdy
                try wp_auto
                wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
                iframe Htok
                unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          iapply BigAndL.bigAndL_cons.2
          isplit
          · simp only [chan.blockingClausePre]
            iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance,
              tch, γa
            isplitr
            · ipureintro; rfl
            isplitr
            · iapply is_bag_is_chan $$ Htch
            iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htch
            inext
            iintro %t -
            -- `http.Error(w, ErrLeaseHTTPTimeout.Error(), 408)`
            iunfold errorsNewVar at HErrT
            icases HErrT with ⟨⟨%xT, #HxT, #HET⟩, -⟩
            wp_auto
            wp_apply HET
            wp_apply hError H _ a R γk _ (W64 408) $$ [$Hw Hhd] as Hw
            · isplitr
              · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
              isplitr
              · ipureintro; decide
              simp only [http.hdrsReady]
              iexists hs'; iframe; ipureintro; exact Hrdy
            try wp_auto
            wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
            iframe Htok
            unfold http.handlerDone; ileft; iexists _, _; iexact Hw
          iapply BigAndL.bigAndL_nil.2
          itrivial
        · -- neither prefix: `400`, the message `unknown request path %q`
          ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
          · iPkgInit
          wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sp ⟨Hsp, -⟩
          try wp_auto
          wp_apply _root_.Perennial.fmt.wp_Sprintf_pure _
            [.lit go!"unknown request path ", .dir none _root_.Perennial.fmt.verb_q] _ _
            [.str R.path] _ (by fmt_encode) (by fmt_fits) (.str _ _ _ .nil) $$ [$Hfmt $Hsp]
            as %msg -
          wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
          · isplitr
            · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
            isplitr
            · ipureintro; decide
            simp only [http.hdrsReady]
            iexists hs'; iframe; ipureintro; exact Hrdy
          try wp_auto
          wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
          iframe Htok
          unfold http.handlerDone; ileft; iexists _, _; iexact Hw
    · -- the read failed: `413` if a `*MaxBytesError` is in the error's tree, else `400`
      cases err with
      | nil => exact absurd rfl Herr.1
      | ok ei =>
      iunfold http.mbErrTree at HEe
      icases HEe with ⟨%Smb, %HSmb, #Htree⟩
      wp_auto
      wp_apply hAsType Smb (GoInterface.ok ei) (T' := Loc) $$ [] as %emb %found -
      · iframe #; ipureintro; exact HSmb
      wp_if_destruct
      · wp_apply hError H _ a R γk _ (W64 400) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists hs'; iframe; ipureintro; exact Hrdy
        -- the deferred `r.Body.Close()`
        wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
        iframe Htok
        unfold http.handlerDone; ileft; iexists _, _; iexact Hw
      · wp_apply hError H _ a R γk _ (W64 413) $$ [$Hw Hhd] as Hw
        · isplitr
          · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
          isplitr
          · ipureintro; decide
          simp only [http.hdrsReady]
          iexists hs'; iframe; ipureintro; exact Hrdy
        -- the deferred `r.Body.Close()`
        wp_apply hClose (GoInterface.ok ri) ri R r' rfl $$ [$Hbody] as %cerr -
        iframe Htok
        unfold http.handlerDone; ileft; iexists _, _; iexact Hw
  · -- not a `POST`: `405`
    wp_apply hError H _ a R γk _ (W64 405) $$ [$Hw Hhd] as Hw
    · isplitr
      · imodintro; iapply Hresp; simp [leasehttp.leaseErrStatuses]
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists []; iframe; ipureintro; exact ⟨Hrh0, http.respHdrsOk_nil⟩
    iframe Htok
    unfold http.handlerDone; ileft; iexists _, _; iexact Hw

end proof

end EtcdGrove
end Perennial
