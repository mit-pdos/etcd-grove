/-
`(*EtcdServer).rangeStream` (`v3_server.go`), proved over its body (#101 item 7 stage 1, 2026-12-21;
until then the trust-boundary axiom `EtcdServer.rangeStream.implOk`): the pages of a streamed range,
each sent as a chunk through the caller's cursor (invariant I-R, `RangeStreamModel.lean`,
`RangeStreamChunk.lean`). The loop's invariant: the counter `count` is the key-values sent `k`, the
request's key a cursor in `o`'s range (`rstream.cursorOk`); after the first page, its read `sv1` (the
stream's one read when the revision is `≥ 0`: `r.Revision` pinned to it) and, when `o` is served exactly
at it, the page's range the rest of `o`'s after `k`, `k` before the stream's end and the page limit
within the total (`rstream.lpOk`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeCtx
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__rangeStream
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__KV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.adjustChunkLimit
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.Range
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.txn.Count
public import Spec.google_golang_org.protobuf.proto.Size
public import Perennial.Spec.bytes.Clone
public import Perennial.Golang.Theory.MinMax
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedVariables false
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

theorem EtcdServer.rangeStream.wp_proof [_root_.Perennial.errors.Assumptions]
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hKV : EtcdServer.KV.spec (GF := GF) (hG := hG))
    (hRange : txn.Range.spec (GF := GF) (hG := hG))
    (hCount : txn.Count.spec (GF := GF) (hG := hG))
    (hSize : proto.Size.spec (GF := GF) (hG := hG))
    (hClone : bytes.Clone.spec (GF := GF) (hG := hG))
    (hAdj : adjustChunkLimit.spec (GF := GF) (hG := hG))
    (HpL : mvcc.api.persistent.law (GF := GF)) (HrL : mvcc.api.mvccState_reachable.law (GF := GF)) :
    EtcdServer.rangeStream.spec (GF := GF) (hG := hG) := by
  have hRange := txn.Range.spec_ctx hRange
  have hCount := txn.Count.spec_ctx hCount
  intro s E ρ γr ctx cd t r o rs Ψ Ξ F C
  wp_start as ⟨#Hsrv, #Hrd, Hmr, Hlr, #Hctx, #Hct, Hto, Hr, %Hvst, #HF, #Hsend, HC, #HW⟩
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, #Hkvf, #HisKV, %Hkveq0, -, -, -, -, #Hlgf, #Hlgn, -, -, -, -, #Hkvi, -⟩
  ihave ⟨#HkS, %Hwit⟩ := srvKVInvsM_kvStoreInv s E γr $$ Hkvi
  haveI := Hwit.1
  haveI := Hwit.2.1
  haveI := Hwit.2.2.1
  haveI := Hwit.2.2.2
  ihave #Hsrv' := Hsrv
  iunfold isServerReqM at Hsrv'
  icases Hsrv' with ⟨⟨%v, #Hv⟩, -⟩
  iunfold srvReqFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, #Hmrb, -⟩
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, -, -, %Hleaf⟩⟩, -⟩
  ihave #HCtxE := applyErrIs_of_isCtxErr $$ Hpkg
  ihave #Papply : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  ihave #HaInit : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Papply
  icases HaInit with ⟨-, -, ⟨-, -, -, -, #HFut, #HCmp, -⟩⟩
  iunfold rangeRequestOwn at Hr
  icases Hr with ⟨%Hrn, %ksl, %esl, %k0, %e, %rev0, %limit, %order, %target, %ser, %ko, %co, %minM,
    %maxM, %minC, %maxC, HK, #Hks, #HE, #Hes, Hlim, Hrev, #Hord, #Htgt, #Hser, #Hko, #Hco, #HminM,
    #HmaxM, #HminC, #HmaxC, %Ho, %Hkb, %Hend⟩
  ihave #HlgnO := zapLoggerOk_orNil _ $$ Hlgn
  iunfold rangeSendOk at Hsend
  icases Hsend with ⟨%si, %Hsi, #HSend⟩
  subst Hsi
  wp_auto
  have hco : o.base.countOnly = co := by rw [Ho]; rfl
  wp_if_destruct
  rotate_left
  · -- count-only: one chunk, the count
    wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
    · iframe #; iframe Hlr
    (try wp_auto)
    wp_apply hKV s w.kv $$ []
    · iframe #
    (try wp_auto)
    ihave HAU := srvApi.au_read (Nx := E.Nx) (Cp := E.Cp) HpL HrL E.kv E.γ E.γs F $$ HkS HF
    ihave Hreq : txn.rangeRequestAt r (DFrac.own 1) o $$ [HK Hlim Hrev]
    · iunfold txn.rangeRequestAt
      isplitr
      · ipureintro; exact Hrn
      iexists ksl, esl, k0, e, rev0, limit, order, target, ser, ko, _, minM, maxM, minC, maxC
      iframe HK Hlim Hrev
      iframe #
      ipureintro; exact ⟨Ho, Hkb, Hend⟩
    wp_apply (hRange ctx cd false w.lg w.kv E.γ r (DFrac.own 1) o false (some t) false
        (srvApi.kvReadAtG E.Nx E.Cp E.γs F)) $$ [Hmr Hto HAU Hreq]
      as %respv %trv %errv ⟨Hmr, Hreq, %Htrv, Hto, %Hteq, %σ, Hq, %Hreach, #Hres, Hhdr, -, -⟩
    · iframe # Hmr Hreq
      isplitl [Hto]
      · simp only [traceutil.ownTraceOpt]; iexact Hto
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitr
      · itrivial
      isplitr
      · ipureintro; exact Hvst
      iunfold srvApi.auRead at HAU
      iexact HAU
    have htv := Hteq t rfl rfl
    subst htv
    iunfold srvApi.kvReadAtG at Hq
    icases Hq with ⟨%Hpre, #Hcert, #Hrok, #Hrc, #Hcp, %Hσ⟩
    have Hwf := (mvcc.api.reach_logWf σ Hσ.1).1
    have Hst2 : 2 ≤ σ.log.length := by
      have := (srvApi.reach_prefix σ Hσ.1).1.length_le
      simpa [mvcc.api.mvccStart] using this
    have hrev : (W64 (σ.rev : Int) : w64) = W64 ((σ.log.length : Int) - 1) := by
      rw [mvcc.api.MvccState.rev]
      show W64 ((σ.log.length - 1 : Nat) : Int) = W64 ((σ.log.length : Int) - 1)
      congr 1
      omega
    ihave #Hres' : txn.rangeResult respv errv σ.log (W64 ((σ.log.length : Int) - 1)) σ.crev o false $$ []
    · rw [← hrev]; iexact Hres
    rcases errv with ei | _
    · ihave ⟨%Hrn0, #HeE⟩ := rangeResult_errIs respv (GoInterface.ok ei) _ _ _ o false
        (by intro h; cases h) Hleaf $$ HFut HCmp HCtxE Hres'
      ihave #HeR := rangeReadErr_of_result respv (GoInterface.ok ei) _ _ _ o false
        (by intro h; cases h) $$ Hres'
      dsimp only
      wp_auto
      iapply HΦ
      iframe Hmr Hlr
      isplitl [Hto]
      · iexists false; iexact Hto
      isplitl [Hreq]
      · iapply rangeRequestBack_of_at r o $$ Hreq
      iright; ileft
      isplitr
      · ipureintro; intro h; cases h
      iframe HeE HeR
      iexists none, 0; iexact HC
    · iunfold txn.rangeResult at Hres'
      icases Hres' with (⟨-, %ef, -, %Herr⟩ | ⟨%Hke, -⟩ | ⟨%Hok, %kvs, %more, #Hresp, %Hsrv⟩ |
        ⟨-, %ec, -, %Herr⟩)
      · cases Herr
      · rw [hco] at Hke; exact absurd Hke.2.1 (by decide)
      rotate_left
      · cases Herr
      iunfold txn.rangeResponseIs at Hresp
      icases Hresp with ⟨%Hrnn, %h, %sl, %ps, #Hh, %Hhnn, #Hhr, #Hkvs, #Hsl, #Hkvsis, #Hmore, #Hcount⟩
      dsimp only
      wp_auto
      ihave %Hv0nn := typedPointsto_not_null _ _ _ $$ «$v0»
      ihave %Hr0nn := typedPointsto_not_null _ _ _ $$ «$r0»
      iStructNamed «$v0»
      ihave HuHpbH : (slice.nil ↦* ([] : List w8)) $$ []
      · iapply ownSlice_nil
      imod pbMsg_alloc etcdserverpb.ResponseHeader _ _ _ _ [] _ (ufWire_nil _)
          $$ [state sizeCache unknownFields HuHpbH] with #HpbH
      · iframe
      ipersist Revision
      iStructNamed «$r0»
      ihave HuHpbR : (slice.nil ↦* ([] : List w8)) $$ []
      · iapply ownSlice_nil
      imod pbMsg_alloc etcdserverpb.RangeResponse _ _ _ _ [] _ (ufWire_nil _)
          $$ [state sizeCache unknownFields HuHpbR] with #HpbR
      · iframe
      ipersist Header
      ipersist Kvs
      ipersist More
      ipersist Count
      ihave %Ha0nn := typedPointsto_not_null _ _ _ $$ «$a0»
      iStructNamed «$a0»
      ihave HuHpbS : (slice.nil ↦* ([] : List w8)) $$ []
      · iapply ownSlice_nil
      imod pbMsg_alloc etcdserverpb.RangeStreamResponse _ _ _ _ [] _ (ufWire_nil _)
          $$ [state sizeCache unknownFields HuHpbS] with #HpbS
      · iframe
      ipersist RangeResponse
      ihave #Hnil : (slice.nil ↦*□ ([] : List Loc)) $$ []
      · iapply ownSlice_nil
      let sv : RangeRead := ⟨σ.log, sint.nat (mvcc.rangeRev (W64 ((σ.log.length : Int) - 1)) o.base.rev)⟩
      let c : RangeChunkM := ⟨[], some (W64 ((σ.log.length : Int) - 1),
        txn.srvCount o (mvcc.stateAt σ.log
          (sint.nat (mvcc.rangeRev (W64 ((σ.log.length : Int) - 1)) o.base.rev))) false, false)⟩
      ihave Hch : rangeChunkOk E F o none 0 sv c «$a0_ptr» $$ [ClusterId MemberId RaftTerm LeaderId]
      · iunfold rangeChunkOk
        isplitl [ClusterId MemberId RaftTerm LeaderId]
        · iunfold rangeChunkM
          iexists «$r0_ptr», slice.nil, [], []
          iframe RangeResponse Kvs Hnil HpbS HpbR
          isplitr
          · ipureintro; exact Ha0nn
          isplitr
          · ipureintro; exact Hr0nn
          isplitr
          · iunfold txn.kvsIs
            isplitr
            · ipureintro; rfl
            imodintro; iintro %i %q %w %hq; simp at hq
          isplitr
          · iapply BigSepL2.bigSepL2_nil.2; iempintro
          isplitr
          · ipureintro; intro k hk; cases hk
          isplitl [ClusterId MemberId RaftTerm LeaderId]
          · iexists «$v0_ptr»; iframe Header Revision HpbH
            isplitr
            · ipureintro; exact Hv0nn
            iunfold hdrIdsOwn; iexists _, _, _, _; iframe ClusterId MemberId RaftTerm LeaderId
          isplitr
          · iexact More
          iexact Count
        isplitr
        · iunfold rangeStreamReadOk
          iframe Hcert Hrok Hrc
          ipureintro; exact ⟨Hwf, Hst2, Hσ.2, Hpre, Hok.1, rfl⟩
        ipureintro
        refine ⟨by simp [c], fun _ => ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
        unfold rangeChunkAt
        rw [if_pos hco]
        refine ⟨rfl, rfl, ?_⟩
        simp only [c, sv, RangeRead.hdr, RangeRead.st, txn.srvCount, hco, ↓reduceIte]
      ihave ⟨HΨ, HΞC⟩ := HW $$ %none %0 %sv %c %«$a0_ptr» HC Hch
      ihave HS := HSend $$ %«$a0_ptr»
      wp_apply HS $$ [HΨ] as %errs HΞ
      · iexact HΨ
      iapply HΦ
      iframe Hmr Hlr
      isplitl [Hto]
      · iexists false; iexact Hto
      isplitl [Hreq]
      · iapply rangeRequestBack_of_at r o $$ Hreq
      rcases errs with es | _
      · iright; iright; iexists «$a0_ptr»; iexact HΞ
      · ileft
        isplitr
        · ipureintro; rfl
        iexists sv, (0 + c.kvs.length)
        ihave H := HΞC $$ HΞ
        rw [show c.fin.isSome = true from rfl]
        iexact H
  · have hlim : o.base.limit = limit := by rw [Ho]; rfl
    have hrev0 : o.base.rev = rev0 := by rw [Ho]; rfl
    have hkey0 : o.key = k0 := by rw [Ho]; rfl
    wp_join iprop(totalLimit_ptr ↦ rstream.totalLim o) with [totalLimit] as totalLimit
    · unfold rstream.totalLim; rw [if_pos (by rw [hlim]; try exact Hif)]
      rw [show (W64 (2 ^ 63 - 1) : w64) = W64 9223372036854775807 from rfl]; iexact totalLimit
    · unfold rstream.totalLim; rw [if_neg (by rw [hlim]; try exact Hif)]; rw [hlim]; iexact totalLimit
    wp_join iprop(r.[etcdserverpb.RangeRequest, go!"Limit"] ↦ rstream.lp0 o ∗
        totalLimit_ptr ↦ rstream.totalLim o ∗ r_ptr ↦ r) with [Hlim totalLimit r] as ⟨Hlim, totalLimit, r⟩
    · have h10 : sint.Z (W64 10 : w64) = 10 := by decide
      rw [h10] at Hif
      unfold rstream.lp0; rw [if_pos Hif]
      (try wp_auto)
      (try wp_auto)
      (try wp_join_done)
      iframe
    · have h10 : sint.Z (W64 10 : w64) = 10 := by decide
      rw [h10] at Hif; unfold rstream.lp0; rw [if_neg Hif]; iframe
    (try wp_auto)
    ihave IH : iprop(∃ (k : Nat) (kc : GoString) (ksl : GoSlice) (R lp hrv : w64)
        (osv ph : Option RangeRead),
      "count" ∷ count_ptr ↦ W64 (k : Int) ∗ "headerRev" ∷ headerRev_ptr ↦ hrv ∗
      "HK" ∷ r.[etcdserverpb.RangeRequest, go!"Key"] ↦ ksl ∗ "#Hkc" ∷ ksl ↦*□ kc ∗
      "Hlim" ∷ r.[etcdserverpb.RangeRequest, go!"Limit"] ↦ lp ∗
      "Hrev" ∷ r.[etcdserverpb.RangeRequest, go!"Revision"] ↦ R ∗
      "Hmr" ∷ mvcc.api.mvccReaders E.γ 1 ∗ "Hlr" ∷ srvLgReader s ∗ "Hto" ∷ traceutil.ownTrace t false ∗
      "HC" ∷ C osv k false ∗ "#Hph" ∷ rangeLoopPh E F o ph k kc R lp hrv osv ∗
      "%Hcur" ∷ ⌜sint.Z ksl.len < 2 ^ 63 - 1 ∧ rstream.cursorOk o kc⌝) $$
        [count headerRev HK Hlim Hrev Hmr Hlr Hto HC]
    · iexists 0, k0, ksl, rev0, rstream.lp0 o, (zero_val w64 : w64), none, none
      iframe count headerRev HK Hlim Hrev Hmr Hlr Hto HC Hks
      isplitr
      · iunfold rangeLoopPh
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, hkey0.symm, hrev0.symm, rfl⟩
        iexact HF
      ipureintro; exact ⟨Hkb, Or.inl hkey0.symm⟩
    wp_for IH
    ihave ⟨%fl, #Hfl, %Hfl⟩ := rangeLoopPh_floor E F o ph k kc R lp hrv osv $$ Hph
    wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
    · iframe #; iframe Hlr
    (try wp_auto)
    wp_apply hKV s w.kv $$ []
    · iframe #
    (try wp_auto)
    ihave HAU := srvApi.au_read (Nx := E.Nx) (Cp := E.Cp) HpL HrL E.kv E.γ E.γs fl $$ HkS Hfl
    ihave Hreq : txn.rangeRequestAt r (DFrac.own 1) (rstream.pageOp o kc R lp) $$ [HK Hlim Hrev]
    · iunfold txn.rangeRequestAt
      isplitr
      · ipureintro; exact Hrn
      iexists ksl, esl, kc, e, R, lp, order, target, ser, ko, _, minM, maxM, minC, maxC
      iframe HK Hlim Hrev
      iframe #
      ipureintro; exact ⟨by rw [Ho]; rfl, Hcur.1, Hend⟩
    wp_apply (hRange ctx cd false w.lg w.kv E.γ r (DFrac.own 1) (rstream.pageOp o kc R lp) false
        (some t) false (srvApi.kvReadAtG E.Nx E.Cp E.γs fl)) $$ [Hmr Hto HAU Hreq]
      as %respv %trv %errv ⟨Hmr, Hreq, %Htrv, Hto, %Hteq, %σ, Hq, %Hreach, #Hres, Hhdr, #Hrt, -⟩
    · iframe # Hmr Hreq
      isplitl [Hto]
      · simp only [traceutil.ownTraceOpt]; iexact Hto
      simp only [Bool.false_eq_true, ↓reduceIte]
      isplitr
      · itrivial
      isplitr
      · ipureintro; exact Hvst
      iunfold srvApi.auRead at HAU
      iexact HAU
    have htv := Hteq t rfl rfl
    subst htv
    iunfold srvApi.kvReadAtG at Hq
    icases Hq with ⟨%Hpre, #Hcert, #Hrok, #Hrc, #Hcp, %Hσ⟩
    have Hwf := (mvcc.api.reach_logWf σ Hσ.1).1
    have Hst2 : 2 ≤ σ.log.length := by
      have := (srvApi.reach_prefix σ Hσ.1).1.length_le
      simpa [mvcc.api.mvccStart] using this
    have hrev : (W64 (σ.rev : Int) : w64) = W64 ((σ.log.length : Int) - 1) := by
      rw [mvcc.api.MvccState.rev]
      show W64 ((σ.log.length - 1 : Nat) : Int) = W64 ((σ.log.length : Int) - 1)
      congr 1
      omega
    ihave #Hres' : txn.rangeResult respv errv σ.log (W64 ((σ.log.length : Int) - 1)) σ.crev
        (rstream.pageOp o kc R lp) false $$ []
    · rw [← hrev]; iexact Hres
    rcases errv with ei | _
    · ihave ⟨%Hrn0, #HeE⟩ := rangeResult_errIs respv (GoInterface.ok ei) _ _ _ _ false
        (by intro h; cases h) Hleaf $$ HFut HCmp HCtxE Hres'
      ihave #HeR := rangeReadErr_of_result respv (GoInterface.ok ei) _ _ _ _ false
        (by intro h; cases h) $$ Hres'
      dsimp only
      wp_auto
      wp_for_post
      iapply HΦ
      iframe Hmr Hlr
      isplitl [Hto]
      · iexists false; iexact Hto
      isplitl [Hreq]
      · iapply rangeRequestBack_of_at r _ $$ Hreq
      iright; ileft
      isplitr
      · ipureintro; intro h; cases h
      iframe HeE HeR
      iexists osv, k; iexact HC
    iunfold txn.rangeResult at Hres'
    icases Hres' with (⟨-, %ef, -, %Herr⟩ | ⟨%Hke, #Hke2⟩ | ⟨%Hok, %kvs, %more, #Hresp, %Hsrv⟩ |
      ⟨-, %ec, -, %Herr⟩)
    · cases Herr
    · iunfold mvcc.rangeKeysErr at Hke2
      icases Hke2 with ⟨-, -, %ii, %ss, %Heq, -⟩
      cases Heq
    rotate_left
    · cases Herr
    iunfold txn.rangeResponseIs at Hresp
    icases Hresp with ⟨%Hrnn, %h, %sl, %ps, #Hh, %Hhnn, #Hhr, #Hkvs, #Hsl, #Hkvsis, #Hmore, #Hcount⟩
    ihave #Hrt' : txn.rangeRespRt respv $$ []
    · iunfold txn.rangeRtIf at Hrt
      icases Hrt with (%Hne | #Hrt)
      · exact absurd rfl Hne
      · iexact Hrt
    ihave ⟨%cs, #Hcs, %Hcsu⟩ := rangeRespRt_kvs respv sl ps $$ Hrt' Hkvs Hsl
    iunfold txn.rangeRequestAt at Hreq
    icases Hreq with ⟨-, %ksl', %esl', %kc', %e', %R', %lp', %order', %target', %ser', %ko', %co', %minM',
      %maxM', %minC', %maxC', HK, -, -, -, Hlim, Hrev, -, -, -, -, -, -, -, -, -, %Hop, -, -⟩
    have hlp' : lp = lp' := congrArg (fun q : OpFull => q.base.limit) Hop
    subst hlp'
    have hR' : R' = R := by
      have := congrArg (fun q : OpFull => q.base.rev) Hop; simp only [rstream.pageOp] at this
      rw [this]; rfl
    subst hR'
    have Hsrv' : txn.srvRangeOk (rstream.pageOp o kc R' lp)
        (mvcc.stateAt σ.log (sint.nat (mvcc.rangeRev (W64 ((σ.log.length : Int) - 1)) R'))) kvs more := Hsrv
    have Hok1 : sint.Z R' ≤ sint.Z (W64 ((σ.log.length : Int) - 1)) := Hok.1
    have Hhd0 : (W64 ((σ.log.length : Int) - 1) : w64) ≠ W64 0 := by
      intro hc; have := congrArg sint.Z hc
      have h1 : sint.Z (W64 ((σ.log.length : Int) - 1) : w64) = (σ.log.length : Int) - 1 := by
        have := Hσ.2; word
      rw [h1] at this; have : sint.Z (W64 0 : w64) = 0 := by decide
      omega
    dsimp only
    wp_auto
    wp_join iprop(∃ (sv1' sv : RangeRead), headerRev_ptr ↦ sv1'.hdr ∗
        r.[etcdserverpb.RangeRequest, go!"Revision"] ↦ rstream.rpin o sv1' ∗
        rangeStreamReadOk E F o sv1' ∗ rangeStreamReadOk E F o sv ∗
        ⌜sv1'.hdr ≠ W64 0 ∧ (0 ≤ sint.Z o.base.rev → sv1' = sv) ∧
          (rangeExact o sv → mvcc.stateAt σ.log
              (sint.nat (mvcc.rangeRev (W64 ((σ.log.length : Int) - 1)) R')) = sv.st ∧
            rstream.pageAt o sv.st kc R' lp k ∧ (osv = none ∧ k = 0 ∨ osv = some sv))⌝ ∗
        r_ptr ↦ r ∗ resp_ptr ↦ respv) with [headerRev Hrev r resp]
      as ⟨%sv1', %sv, headerRev, Hrev, #Hsv1, #Hsv, %Hsvp, r, resp⟩
    · -- the first page: `headerRev`, and `r.Revision` pinned when `0`
      rcases ph with _ | sv1
      rotate_left
      · iunfold rangeLoopPh at Hph
        icases Hph with ⟨-, %Hp1⟩
        exact absurd Hp1.1.symm Hp1.2.1
      iunfold rangeLoopPh at Hph
      icases Hph with ⟨%Hp0, -⟩
      obtain ⟨-, hosv, hk0, hkc, hR, hlp⟩ := Hp0
      subst hosv hk0 hkc hR hlp
      let sv : RangeRead := ⟨σ.log, sint.nat (mvcc.rangeRev (W64 ((σ.log.length : Int) - 1)) o.base.rev)⟩
      ihave #Hsv : rangeStreamReadOk E F o sv $$ []
      · iunfold rangeStreamReadOk
        iframe Hcert Hrok Hrc
        ipureintro; exact ⟨Hwf, Hst2, Hσ.2, Hfl.1.trans Hpre, Hok1, rfl⟩
      (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        (try wp_join_done)
        iexists sv, sv
        have hrp : rstream.rpin o sv = W64 ((σ.log.length : Int) - 1) := by
          unfold rstream.rpin; rw [if_pos Hif]; rfl
        rw [hrp]
        iframe
        iframe #
        ipureintro
        exact ⟨Hhd0, fun _ => rfl, fun _ => ⟨rfl, rstream.pageAt_first o _ _, Or.inl ⟨trivial, trivial⟩⟩⟩
      · (try wp_auto)
        (try wp_join_done)
        iexists sv, sv
        have hrp : rstream.rpin o sv = o.base.rev := by
          unfold rstream.rpin; rw [if_neg Hif]
        rw [hrp]
        iframe
        iframe #
        ipureintro
        exact ⟨Hhd0, fun _ => rfl, fun _ => ⟨rfl, rstream.pageAt_first o _ _, Or.inl ⟨trivial, trivial⟩⟩⟩
    · -- a later page: as before
      rcases ph with _ | sv1
      · iunfold rangeLoopPh at Hph
        icases Hph with ⟨%Hp0, -⟩
        exact absurd Hp0.1 Hif
      iunfold rangeLoopPh at Hph
      icases Hph with ⟨#Hr1, %Hp1⟩
      obtain ⟨hhrv, hhd, hR, hosv, hpage⟩ := Hp1
      have hfl : fl = sv1.log := Hfl.2 sv1 rfl
      subst hfl
      ihave #Hr1' := Hr1
      iunfold rangeStreamReadOk at Hr1'
      icases Hr1' with ⟨-, -, -, %Hq1⟩
      by_cases h0 : 0 ≤ sint.Z o.base.rev
      · iexists sv1, sv1
        rw [← hhrv, ← hR]
        iframe
        iframe #
        ipureintro
        refine ⟨hhrv ▸ hhd, fun _ => rfl, fun hx => ⟨?_, hpage hx, Or.inr (hosv h0)⟩⟩
        rw [hR]
        exact rstream.read_pinned o sv1 σ.log Hpre Hq1.2.1 Hσ.2 Hq1.2.2.2.2.1 Hq1.2.2.2.2.2 h0
      · let sv : RangeRead :=
          ⟨σ.log, sint.nat (mvcc.rangeRev (W64 ((σ.log.length : Int) - 1)) o.base.rev)⟩
        have hRo : R' = o.base.rev := by
          rw [hR]; unfold rstream.rpin; rw [if_neg]; intro hz; apply h0; rw [hz]; decide
        ihave #Hsv : rangeStreamReadOk E F o sv $$ []
        · iunfold rangeStreamReadOk
          iframe Hcert Hrok Hrc
          ipureintro
          exact ⟨Hwf, Hst2, Hσ.2, Hq1.2.2.2.1.trans Hpre, hRo ▸ Hok1, rfl⟩
        iexists sv1, sv
        rw [← hhrv, ← hR]
        iframe
        iframe #
        ipureintro
        exact ⟨hhrv ▸ hhd, fun h => absurd h h0, fun hx => absurd hx.2.1 h0⟩
    ihave %Hpl := ownSlice_len _ _ _ $$ Hsl
    ihave #Hk2 := Hkvsis
    iunfold txn.kvsIs at Hk2
    icases Hk2 with ⟨%Hpk, -⟩
    have hslen : sl.len = W64 (kvs.length : Int) := by
      rw [← Hpk]; obtain ⟨h1, h2⟩ := Hpl; rw [h1]; unfold sint.nat; word
    rw [hslen, show (W64 (k : Int) : w64) + W64 (kvs.length : Int) = W64 ((k + kvs.length : Nat) : Int) by
      push_cast; exact (BitVec.ofInt_add _ _).symm]
    obtain ⟨Hin, Hmc⟩ := rstream.page_cursor o _ (rstream.stateAt_sorted' σ.log _) kc Hcur.2 R' lp kvs more Hsrv'
    rcases more with _ | _
    · -- no `More`: the last chunk
      wp_auto
      rename_i outp
      irename : ((_ : Loc) ↦ (_ : etcdserverpb.ResponseHeader) : IProp GF) => Hhv
      ihave %Hhvnn := typedPointsto_not_null _ _ _ $$ Hhv
      ihave %Houtnn := typedPointsto_not_null _ _ _ $$ «$r0»
      iStructNamed Hhv
      ihave HuHpbH : (slice.nil ↦* ([] : List w8)) $$ []
      · iapply ownSlice_nil
      imod pbMsg_alloc etcdserverpb.ResponseHeader _ _ _ _ [] _ (ufWire_nil _)
          $$ [state sizeCache unknownFields HuHpbH] with #HpbH
      · iframe
      ipersist Revision
      iStructNamed «$r0»
      ihave HuHpbR : (slice.nil ↦* ([] : List w8)) $$ []
      · iapply ownSlice_nil
      imod pbMsg_alloc etcdserverpb.RangeResponse _ _ _ _ [] _ (ufWire_nil _)
          $$ [state sizeCache unknownFields HuHpbR] with #HpbR
      · iframe
      ipersist Header
      ipersist Kvs
      ipersist More
      ipersist Count
      ihave %Ha0nn := typedPointsto_not_null _ _ _ $$ «$a0»
      iStructNamed «$a0»
      ihave HuHpbS : (slice.nil ↦* ([] : List w8)) $$ []
      · iapply ownSlice_nil
      imod pbMsg_alloc etcdserverpb.RangeStreamResponse _ _ _ _ [] _ (ufWire_nil _)
          $$ [state sizeCache unknownFields HuHpbS] with #HpbS
      · iframe
      ipersist RangeResponse
      ihave Hch : rangeChunkOk E F o osv k sv
          ⟨kvs, some (sv1'.hdr, W64 ((k + kvs.length : Nat) : Int), false)⟩ «$a0_ptr» $$
          [ClusterId MemberId RaftTerm LeaderId]
      · iunfold rangeChunkOk
        isplitl [ClusterId MemberId RaftTerm LeaderId]
        · iunfold rangeChunkM
          iexists outp, sl, ps, cs
          iframe RangeResponse Kvs Hsl Hkvsis HpbS HpbR Hcs
          isplitr
          · ipureintro; exact Ha0nn
          isplitr
          · ipureintro; exact Houtnn
          isplitr
          · ipureintro; exact Hcsu
          isplitl [ClusterId MemberId RaftTerm LeaderId]
          · iexists «$r0_ptr»; iframe Header Revision HpbH
            isplitr
            · ipureintro; exact Hhvnn
            iunfold hdrIdsOwn; iexists _, _, _, _; iframe ClusterId MemberId RaftTerm LeaderId
          isplitr
          · iexact More
          iexact Count
        isplitr
        · iexact Hsv
        ipureintro
        refine ⟨Hin, fun hx => ?_⟩
        obtain ⟨hst, hpage, hosv⟩ := Hsvp.2.2 hx
        refine ⟨hosv, ?_⟩
        rw [Hsvp.2.1 hx.2.1]
        exact rstream.chunk_nomore o sv hx hco kc R' lp k hpage kvs (hst ▸ Hsrv')
      ihave ⟨HΨ, HΞC⟩ := HW $$ %osv %k %sv %_ %«$a0_ptr» HC Hch
      ihave HS := HSend $$ %«$a0_ptr»
      wp_apply HS $$ [HΨ] as %errs HΞ
      · iexact HΨ
      rcases errs with es | _
      · wp_auto
        wp_for_post
        iapply HΦ
        iframe Hmr Hlr
        isplitl [Hto]
        · iexists false; iexact Hto
        isplitl [HK Hlim Hrev]
        · iunfold rangeRequestBack; iexists _, _, _; iframe HK Hlim Hrev
        iright; iright; iexists «$a0_ptr»; iexact HΞ
      · wp_auto
        wp_for_post
        iapply HΦ
        iframe Hmr Hlr
        isplitl [Hto]
        · iexists false; iexact Hto
        isplitl [HK Hlim Hrev]
        · iunfold rangeRequestBack; iexists _, _, _; iframe HK Hlim Hrev
        ileft
        isplitr
        · ipureintro; rfl
        ihave H := HΞC $$ HΞ
        simp only [Option.isSome_some]
        iexists sv, _
        iexact H
    · -- `More`: the next key, `append(bytes.Clone(lastKey), 0)`
      obtain ⟨hne, hcurN⟩ := Hmc rfl
      obtain ⟨v, hv⟩ : ∃ v, kvs.getLast? = some v := by
        cases h : kvs.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
        | some v => exact ⟨v, rfl⟩
      have hvi : kvs[kvs.length - 1]? = some v := by rw [List.getLast?_eq_getElem?] at hv; exact hv
      have hvm : v ∈ kvs := List.mem_of_getLast? hv
      have hkl : 0 < kvs.length := List.length_pos_iff.2 hne
      obtain ⟨p, hp⟩ : ∃ p, ps[kvs.length - 1]? = some p :=
        ⟨ps[kvs.length - 1]'(by omega), List.getElem?_eq_getElem _⟩
      have hvk : v.key.length ≤ etcdKeyMax :=
        rstream.page_keys _ σ.log _ _ (mvcc.api.reach_putsLe σ Hσ.1).1 kvs true Hsrv' v hvm
      ihave #Hk3 := Hkvsis
      iunfold txn.kvsIs at Hk3
      icases Hk3 with ⟨-, #Hall⟩
      ihave #Hpv := Hall $$ %(kvs.length - 1) %p %v %hp %hvi
      iunfold txn.kvIs at Hpv
      icases Hpv with ⟨%keySl, %valSl, #HkeyF, #Hkey, -, -, -, -, -, -, %Hpnn⟩
      icases ownSlice_elem_acc ((kvs.length : Int) - 1) p sl DFrac.discard ps (by omega)
        (by rw [show ((kvs.length : Int) - 1).toNat = kvs.length - 1 by omega]; exact hp) $$ Hsl
        with ⟨#Hpe, -⟩
      ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
      · iPkgInit
      wp_auto
      have hlenZ : sint.Z sl.len = (kvs.length : Int) := by
        rw [hslen]; obtain ⟨h1, h2⟩ := Hpl; rw [Hpk] at h1; unfold sint.nat at h1; word
      have hidx : sint.Z (sl.len - W64 1) = (kvs.length : Int) - 1 := by
        have : (1 : Int) ≤ sint.Z sl.len := by omega
        word
      rw [if_pos (by rw [hidx, hlenZ]; omega), hidx]
      wp_auto
      wp_apply (hClone keySl DFrac.discard v.key) $$ [Hkey] as %ks' ⟨-, Hks', Hcap⟩
      · iframe #
      wp_apply wp_slice_literal (V := w8) [W8 0]
      isplitr
      · ipureintro; rfl
      iintro %lit ⟨Hlit, -⟩
      wp_apply wp_slice_append ks' _ _ _ _ $$ [$Hks' $Hcap $Hlit] as %nk ⟨Hnk, -, -⟩
      ihave %Hnkl := ownSlice_len _ _ _ $$ Hnk
      imod ownSlice_persist _ _ _ $$ Hnk with #Hnk
      have hnkb : sint.Z nk.len < 2 ^ 63 - 1 := by
        obtain ⟨h1, h2⟩ := Hnkl
        simp only [List.length_append, List.length_singleton] at h1
        unfold sint.nat at h1
        have : etcdKeyMax = 2 ^ 27 - 2 ^ 19 := rfl
        word
      wp_if_destruct
      · -- the total limit reached: the last chunk, with the count of the rest
        wp_apply hLg s w.lg $$ [Hlr] as ⟨-, Hlr⟩
        · iframe #; iframe Hlr
        (try wp_auto)
        wp_apply hKV s w.kv $$ []
        · iframe #
        (try wp_auto)
        ihave #Hsv1' := Hsv1
        iunfold rangeStreamReadOk at Hsv1'
        icases Hsv1' with ⟨#Hfl1, -, -, %Hq1⟩
        ihave HAU2 := srvApi.au_read (Nx := E.Nx) (Cp := E.Cp) HpL HrL E.kv E.γ E.γs sv1'.log $$ HkS Hfl1
        wp_apply (hCount ctx cd w.lg w.kv E.γ nk esl (v.key ++ [W8 0]) e (rstream.rpin o sv1') (some trv)
            false (srvApi.kvReadAtG E.Nx E.Cp E.γs sv1'.log)) $$ [Hmr Hto HAU2]
          as %rem %cerr ⟨Hmr, ⟨%tr2, Hto, %Htr2⟩, %σc, Hqc, %Hreachc, Hcres⟩
        · iframe # Hmr
          isplitl [Hto]
          · simp only [traceutil.ownTraceOpt]; iexact Hto
          isplitr
          · ipureintro; exact hnkb
          isplitr
          · ipureintro; exact Hend
          iunfold srvApi.auRead at HAU2
          iexact HAU2
        have htr2 := Htr2 trv rfl rfl
        subst htr2
        iunfold srvApi.kvReadAtG at Hqc
        icases Hqc with ⟨%Hprec, -, -, -, -, %Hσc⟩
        icases Hcres with (%Hc1 | ⟨%Hc2, %ef, #Hef, %Hefe⟩ | ⟨%Hc3, %ec, #Hec, %Hece⟩)
        rotate_left
        · -- `ErrFutureRev`
          subst Hefe
          wp_auto
          wp_for_post
          iapply HΦ
          iframe Hmr Hlr
          isplitl [Hto]
          · iexists false; iexact Hto
          isplitl [HK Hlim Hrev]
          · iunfold rangeRequestBack; iexists _, _, _; iframe HK Hlim Hrev
          iright; ileft
          isplitr
          · ipureintro; intro h; cases h
          isplitr
          · iapply errVar_applyErrIs _ _ $$ HFut
            iexists ef; iframe Hef; ipureintro; rfl
          isplitr
          · iunfold rangeReadErr; ileft; iexists ef; iframe Hef; ipureintro; rfl
          iexists osv, k; iexact HC
        · -- `ErrCompacted`
          subst Hece
          wp_auto
          wp_for_post
          iapply HΦ
          iframe Hmr Hlr
          isplitl [Hto]
          · iexists false; iexact Hto
          isplitl [HK Hlim Hrev]
          · iunfold rangeRequestBack; iexists _, _, _; iframe HK Hlim Hrev
          iright; ileft
          isplitr
          · ipureintro; intro h; cases h
          isplitr
          · iapply errVar_applyErrIs _ _ $$ HCmp
            iexists ec; iframe Hec; ipureintro; rfl
          isplitr
          · iunfold rangeReadErr; iright; ileft; iexists ec; iframe Hec; ipureintro; rfl
          iexists osv, k; iexact HC
        obtain ⟨hce, -, hrem⟩ := Hc1
        subst hce
        wp_auto
        have hre : txn.rangeEndOf esl e = o.base.rangeEnd := by rw [Ho]; rfl
        have hrem' : rangeExact o sv → rem = W64 ((rangeIn sv.st
            (txn.countOp (v.key ++ [W8 0]) o.base.rangeEnd (rstream.rpin o sv1'))).length : Int) :=
          fun hx => by
            have e1 := Hsvp.2.1 hx.2.1
            have hst := rstream.read_pinned o sv1' σc.log Hprec Hq1.2.1 Hσc.2 Hq1.2.2.2.2.1
              Hq1.2.2.2.2.2 hx.2.1
            have hl2 := Hprec.length_le
            have hrv : (W64 ((σc.log.length : Int) - 1) : w64) = W64 (σc.rev : Int) := by
              unfold mvcc.api.MvccState.rev; have := Hq1.2.1; congr 1; omega
            rw [← hrv, hst, hre] at hrem
            rw [hrem, ← e1]
        irename : ((_ : Loc) ↦ (_ : etcdserverpb.ResponseHeader) : IProp GF) => Hhv
        ihave %Hhvnn := typedPointsto_not_null _ _ _ $$ Hhv
        ihave %Houtnn := typedPointsto_not_null _ _ _ $$ «$r0»
        iStructNamed Hhv
        ihave HuHpbH : (slice.nil ↦* ([] : List w8)) $$ []
        · iapply ownSlice_nil
        imod pbMsg_alloc etcdserverpb.ResponseHeader _ _ _ _ [] _ (ufWire_nil _)
            $$ [state sizeCache unknownFields HuHpbH] with #HpbH
        · iframe
        ipersist Revision
        iStructNamed «$r0»
        ihave HuHpbR : (slice.nil ↦* ([] : List w8)) $$ []
        · iapply ownSlice_nil
        imod pbMsg_alloc etcdserverpb.RangeResponse _ _ _ _ [] _ (ufWire_nil _)
            $$ [state sizeCache unknownFields HuHpbR] with #HpbR
        · iframe
        ipersist Header
        ipersist Kvs
        ipersist More
        ipersist Count
        ihave %Ha0nn := typedPointsto_not_null _ _ _ $$ «$a0»
        iStructNamed «$a0»
        ihave HuHpbS : (slice.nil ↦* ([] : List w8)) $$ []
        · iapply ownSlice_nil
        imod pbMsg_alloc etcdserverpb.RangeStreamResponse _ _ _ _ [] _ (ufWire_nil _)
            $$ [state sizeCache unknownFields HuHpbS] with #HpbS
        · iframe
        ipersist RangeResponse
        ihave Hch : rangeChunkOk E F o osv k sv
            ⟨kvs, some (sv1'.hdr, W64 ((k + kvs.length : Nat) : Int) + rem, true)⟩ «$a0_ptr» $$
            [ClusterId MemberId RaftTerm LeaderId]
        · iunfold rangeChunkOk
          isplitl [ClusterId MemberId RaftTerm LeaderId]
          · iunfold rangeChunkM
            iexists _, sl, ps, cs
            iframe RangeResponse Kvs Hsl Hkvsis HpbS HpbR Hcs
            isplitr
            · ipureintro; exact Ha0nn
            isplitr
            · ipureintro; exact Houtnn
            isplitr
            · ipureintro; exact Hcsu
            isplitl [ClusterId MemberId RaftTerm LeaderId]
            · iexists «$r0_ptr»; iframe Header Revision HpbH
              isplitr
              · ipureintro; exact Hhvnn
              iunfold hdrIdsOwn; iexists _, _, _, _; iframe ClusterId MemberId RaftTerm LeaderId
            isplitr
            · iexact More
            iexact Count
          isplitr
          · iexact Hsv
          ipureintro
          refine ⟨Hin, fun hx => ?_⟩
          obtain ⟨hst, hpage, hosv⟩ := Hsvp.2.2 hx
          refine ⟨hosv, ?_⟩
          rw [hrem' hx, Hsvp.2.1 hx.2.1]
          exact rstream.chunk_more_done o sv hx hco kc R' lp k hpage kvs (hst ▸ Hsrv') Hif v hv _
        ihave ⟨HΨ, HΞC⟩ := HW $$ %osv %k %sv %_ %«$a0_ptr» HC Hch
        ihave HS := HSend $$ %«$a0_ptr»
        wp_apply HS $$ [HΨ] as %errs HΞ
        · iexact HΨ
        rcases errs with es | _
        · wp_auto
          wp_for_post
          iapply HΦ
          iframe Hmr Hlr
          isplitl [Hto]
          · iexists false; iexact Hto
          isplitl [HK Hlim Hrev]
          · iunfold rangeRequestBack; iexists _, _, _; iframe HK Hlim Hrev
          iright; iright; iexists «$a0_ptr»; iexact HΞ
        · wp_auto
          wp_for_post
          iapply HΦ
          iframe Hmr Hlr
          isplitl [Hto]
          · iexists false; iexact Hto
          isplitl [HK Hlim Hrev]
          · iunfold rangeRequestBack; iexists _, _, _; iframe HK Hlim Hrev
          ileft
          isplitr
          · ipureintro; rfl
          ihave H := HΞC $$ HΞ
          simp only [Option.isSome_some]
          iexists sv, _
          iexact H
      · -- a chunk before the last
        ihave %Houtnn := typedPointsto_not_null _ _ _ $$ «$r0»
        iStructNamed «$r0»
        ihave HuHpbR : (slice.nil ↦* ([] : List w8)) $$ []
        · iapply ownSlice_nil
        imod pbMsg_alloc etcdserverpb.RangeResponse _ _ _ _ [] _ (ufWire_nil _)
            $$ [state sizeCache unknownFields HuHpbR] with #HpbR
        · iframe
        ipersist Header
        ipersist Kvs
        ipersist More
        ipersist Count
        ihave %Ha0nn := typedPointsto_not_null _ _ _ $$ «$a0»
        iStructNamed «$a0»
        ihave HuHpbS : (slice.nil ↦* ([] : List w8)) $$ []
        · iapply ownSlice_nil
        imod pbMsg_alloc etcdserverpb.RangeStreamResponse _ _ _ _ [] _ (ufWire_nil _)
            $$ [state sizeCache unknownFields HuHpbS] with #HpbS
        · iframe
        ipersist RangeResponse
        have Hmid := fun hx : rangeExact o sv =>
          rstream.chunk_more_mid o sv hx hco kc R' lp k (Hsvp.2.2 hx).2.1 kvs ((Hsvp.2.2 hx).1 ▸ Hsrv') Hif
        ihave Hch : rangeChunkOk E F o osv k sv ⟨kvs, none⟩ «$a0_ptr» $$ []
        · iunfold rangeChunkOk
          isplitr
          · iunfold rangeChunkM
            iexists «$r0_ptr», sl, ps, cs
            iframe RangeResponse Kvs Hsl Hkvsis HpbS HpbR Hcs
            isplitr
            · ipureintro; exact Ha0nn
            isplitr
            · ipureintro; exact Houtnn
            isplitr
            · ipureintro; exact Hcsu
            isplitr
            · iexact Header
            isplitr
            · iexact More
            rw [show (W64 0 : w64) = 0 from rfl]
            iexact Count
          isplitr
          · iexact Hsv
          ipureintro
          exact ⟨Hin, fun hx => ⟨(Hsvp.2.2 hx).2.2, (Hmid hx).1⟩⟩
        ihave ⟨HΨ, HΞC⟩ := HW $$ %osv %k %sv %_ %«$a0_ptr» HC Hch
        ihave HS := HSend $$ %«$a0_ptr»
        wp_apply HS $$ [HΨ] as %errs HΞ
        · iexact HΨ
        rcases errs with es | _
        · wp_auto
          wp_for_post
          iapply HΦ
          iframe Hmr Hlr
          isplitl [Hto]
          · iexists false; iexact Hto
          isplitl [HK Hlim Hrev]
          · iunfold rangeRequestBack; iexists _, _, _; iframe HK Hlim Hrev
          iright; iright; iexists «$a0_ptr»; iexact HΞ
        ihave HC := HΞC $$ HΞ
        wp_auto
        iunfold txn.rangeHdr at Hhdr
        ihave Hho := Hhdr $$ %rfl
        ihave #Hproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
        · iPkgInit
        ihave #Hresp2 : txn.rangeResponseIs respv (W64 ((σ.log.length : Int) - 1)) kvs true
            (txn.srvCount (rstream.pageOp o kc R' lp)
              (mvcc.stateAt σ.log (sint.nat (mvcc.rangeRev (W64 ((σ.log.length : Int) - 1))
                (rstream.pageOp o kc R' lp).base.rev))) false) $$ []
        · iunfold txn.rangeResponseIs
          isplitr
          · ipureintro; exact Hrnn
          iexists h, sl, ps
          iframe #
          ipureintro; exact Hhnn
        wp_apply (hSize.2.1 respv _ kvs true _) $$ [Hho] as %sz -
        · iframe # Hho
        wp_apply (hAdj lp sz _) as %adj %Hadj
        wp_apply wp_min_int64
        wp_for_post
        simp only [Option.isSome_none]
        iframe
        iexists (k + kvs.length), (v.key ++ [W8 0]), nk, rstream.rpin o sv1',
          (if sint.Z adj < sint.Z (rstream.totalLim o - W64 ((k + kvs.length : Nat) : Int)) then adj
            else rstream.totalLim o - W64 ((k + kvs.length : Nat) : Int)), sv1'.hdr, some sv, some sv1'
        iframe
        isplitr
        · iexact Hnk
        isplitr
        · iunfold rangeLoopPh
          isplitr
          · iexact Hsv1
          ipureintro
          refine ⟨rfl, Hsvp.1, rfl, fun h0 => by rw [Hsvp.2.1 h0], fun hx1 => ?_⟩
          have e := Hsvp.2.1 hx1.2.1
          rw [e] at hx1 ⊢
          obtain ⟨-, hl1, hl2, hnx⟩ := Hmid hx1
          exact hnx v hv _ adj (Hadj.2 (by omega) hl2).1
        ipureintro
        exact ⟨hnkb, hcurN v hvm⟩

end proof

end EtcdGrove
end Perennial
