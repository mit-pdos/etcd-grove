/-
Proof of `Spec/google_golang_org/grpc/serverTransport__operateHeaders.lean` over the model's body (#81
stage A7).
-/
module

public import Spec.google_golang_org.grpc.serverTransport__operateHeaders
public import Spec.google_golang_org.grpc.serverTransport__writeEarlyAbort
public import Spec.google_golang_org.grpc.serverTransport__write
public import Spec.google_golang_org.grpc.serverTransportStream__closeStream
public import Spec.google_golang_org.grpc.newRecvQueue
public import Spec.google_golang_org.grpc.modelChoose
public import Spec.google_golang_org.grpc.modelChooseLength
public import Spec.google_golang_org.grpc.isReservedHeader
public import Spec.google_golang_org.grpc.isWhitelistedHeader
public import Spec.google_golang_org.grpc.decodeTimeout
public import Spec.google_golang_org.grpc.decodeMetadataHeaderE
public import Spec.google_golang_org.grpc.appendReset
public import Spec.google_golang_org.grpc.contextErr
public import Spec.google_golang_org.grpc.internal.grpcutil.ContentSubtype
public import Spec.google_golang_org.grpc.status.NewNoDetails
public import Spec.google_golang_org.grpc.status.NewfNoDetails
public import Spec.google_golang_org.grpc.metadata.NewIncomingContext
public import Proof.google_golang_org.grpc.mem.SliceLoop
public import Proof.fmt.SprintfPure
public import Perennial.Spec.fmt.Sprintf
public import Spec.context.Err
public import Perennial.Spec.time.AfterFunc
public import Perennial.Spec.time.Timer__Stop
public import Perennial.Spec.context.WithTimeout
public import Perennial.Proof.context.Results
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

-- Build speed: the unused-variables linter cost 0.7s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

attribute [-instance] pure_wp_slice_for_range

set_option hygiene false in
/-- `mdata[k] = append(mdata[k], v)`: `mdOwn_acc` at `k`, the lookup, the one-element literal, the
append and the insert, back to `mdOwn` at `mdApp`. Leaves `Hmd`. -/
local macro "md_app" k:term:max v:term:max : tactic => `(tactic| (
  icases mdOwn_acc mp _ $k $$ Hmd with ⟨%ms, Hm, Hsl, Hcap, Hback⟩
  (try wp_auto)
  wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mp ms $k (DFrac.own 1)) $$ Hm
    as Hm
  (try wp_auto)
  wp_bind (App (Val (GoInstruction (CompositeLiteral
    (go.SliceType go.string)))) (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := GoString) (t := go.string) [$v]
  (try wp_auto)
  isplitl []
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  wp_apply wp_slice_append (V := GoString) $$ [Hsl Hcap Hlsl] as %nsl ⟨Hsl, Hcap, -⟩
  · iframe
  (try wp_auto)
  wp_apply (wp_mapInsert go.string mp ms $k nsl) $$ Hm as Hm
  ihave Hmd := Hback $$ Hsl Hcap Hm))

set_option hygiene false in
/-- The end of a loop iteration: the state after `ohStep` (`hst`), framed. -/
local macro "oh_close" : tactic => `(tactic| (
  rw [hst]
  simp only
  isplitl []
  · ipureintro; first | exact Or.inl trivial | exact Or.inr trivial | trivial | (left; rfl) | (right; rfl)
  iframe
  ipureintro; first | exact Hmdok | exact mdApp_ok _ _ _ hxl Hmdok))

set_option hygiene false in
/-- The loop's default case after the reserved-header check: `decodeMetadataHeader`, then the error's
`headerError` (and `break`) or `mdata[k] = append(mdata[k], v)`. Needs `hnr`: not (reserved and not
whitelisted). -/
local macro "oh_decode" : tactic => `(tactic| (
  wp_apply (wp_decodeMetadataHeader x.Name' x.Value') as %r %err ⟨%hd, #Hfe⟩
  (try wp_auto)
  obtain ⟨hiff, hout⟩ := hd
  cases err with
  | nil =>
    obtain ⟨o, ho⟩ : ∃ o, grpcHdr.mdHdrDec x.Name' x.Value' = some o :=
      Option.isSome_iff_exists.1 (hiff.1 rfl)
    have hro := hout o ho
    subst hro
    have hst : ohStep a (x.Name', x.Value') = { a with md := mdApp a.md x.Name' r } := by
      unfold ohStep; simp_all
    (try wp_auto)
    md_app x.Name' r
    (try wp_auto)
    oh_close
  | ok ii =>
    have hnone : grpcHdr.mdHdrDec x.Name' x.Value' = none := by
      cases h : grpcHdr.mdHdrDec x.Name' x.Value' with
      | none => rfl
      | some _ => exact absurd (hiff.2 (by simp [h])) (by intro h'; cases h')
    have hst : ohStep a (x.Name', x.Value') = { a with herr := true } := by
      unfold ohStep; simp_all
    (try wp_auto)
    ihave #Hfe3 : iprop(⌜methodSet ii.ty !! go!"Format" = none ∧
        methodSet ii.ty !! go!"Error" = some _root_.Perennial.fmt.noArgStringSig⌝ ∗
        _root_.Perennial.fmt.stringMethodSpec ii go!"Error") $$ [Hfe]
    · ihave #Hfe2 := fmtErrorOkOrNil_ne (GF := GF) (GoInterface.ok ii) (by intro h; cases h) $$ Hfe
      unfold fmtErrorOk
      iexact Hfe2
    icases Hfe3 with ⟨%hF, #HE⟩
    ihave #Harg := fmt.isArg_error ii hF.1 hF.2 $$ HE
    ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
    · iPkgInit
    wp_bind (App (Val (GoInstruction (CompositeLiteral
      (go.SliceType go.any)))) (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := GoInterface) (t := go.any) [_, _, _]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply (wp_Newf (W32 13) _
        [.lit go!"malformed binary metadata ", .dir none _root_.Perennial.fmt.verb_q,
          .lit go!" in header ", .dir none _root_.Perennial.fmt.verb_q, .lit go!": ",
          .dir none _root_.Perennial.fmt.verb_v] _
        _ [.str x.Value', .str x.Name', .method fun _ => True] (DFrac.own 1) (by fmt_encode) (by fmt_fits))
      $$ [Hasl] as %st ⟨%m, -, -, %hout2, #Hst, #Hnd⟩
    · iframe Hasl
      iapply BigSepL2.bigSepL2_cons.2
      isplitl []
      · unfold _root_.Perennial.fmt.isArg; ipureintro; exact _root_.Perennial.fmt.StrArg.str _
      iapply BigSepL2.bigSepL2_cons.2
      isplitl []
      · unfold _root_.Perennial.fmt.isArg; ipureintro; exact _root_.Perennial.fmt.StrArg.str _
      iapply BigSepL2.bigSepL2_cons.2
      isplitl []
      · iexact Harg
      iapply BigSepL2.bigSepL2_nil.2; itrivial
    obtain ⟨r2, rfl⟩ : ∃ r2, m = go!"malformed binary metadata " ++ r2 := by
      cases hout2; exact ⟨_, rfl⟩
    (try wp_auto)
    rw [hst]
    simp only
    isplitl []
    · ipureintro; first | exact Or.inl trivial | exact Or.inr trivial | trivial | (left; rfl) | (right; rfl)
    iframe
    isplitl []
    · unfold srvHerrIs
      iright
      isplitl []
      · ipureintro; rfl
      iexists _, _
      iframe #
      ipureintro; rfl
    ipureintro; exact Hmdok))

set_option hygiene false in
/-- The first early abort (`:authority` or `host` given more than once): the message's `Sprintf` over
the two lengths, `status.New(Internal, …)`, `writeEarlyAbort(…, 400)`, `return nil, false`. -/
local macro "oh_abort1" : tactic => `(tactic| (
  icases mdOwn_lookup mp a.md go!":authority" $$ Hmd with ⟨%ms1, Hm, %Hl1, Hback⟩
  wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mp ms1 go!":authority"
    (DFrac.own 1)) $$ Hm as Hm
  ihave Hmd := Hback $$ Hm
  (try wp_auto)
  icases mdOwn_lookup mp a.md go!"host" $$ Hmd with ⟨%ms2, Hm, %Hl2, Hback⟩
  wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mp ms2 go!"host"
    (DFrac.own 1)) $$ Hm as Hm
  ihave Hmd := Hback $$ Hm
  (try wp_auto)
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_bind (App (Val (GoInstruction (CompositeLiteral
    (go.SliceType go.any)))) (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := GoInterface) (t := go.any) [_, _]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  wp_apply (wp_Sprintf _
      [.lit go!"num values of :authority: ", .dir none _root_.Perennial.fmt.verb_v,
        .lit go!", num values of host: ", .dir none _root_.Perennial.fmt.verb_v,
        .lit go!", both must only have 1 value as per HTTP/2 spec"] _ _
      [.int _, .int _] (DFrac.own 1) (by fmt_encode) (by fmt_fits)) $$ [Hasl] as %msg ⟨-, -, %hout⟩
  · iframe Hasl
    iapply BigSepL2.bigSepL2_cons.2
    isplitl []
    · unfold _root_.Perennial.fmt.isArg; ipureintro; exact .int _
    iapply BigSepL2.bigSepL2_cons.2
    isplitl []
    · unfold _root_.Perennial.fmt.isArg; ipureintro; exact .int _
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  obtain ⟨rm, rfl⟩ : ∃ rm, msg = go!"num values of :authority: " ++ rm := by
    cases hout; exact ⟨_, rfl⟩
  (try wp_auto)
  wp_apply (wp_New (W32 13) _) as %st ⟨#Hst, #Hnd⟩
  (try wp_auto)
  wp_apply (wp_writeEarlyAbort t Svc Ps sc γ a.csub st (W32 13) _ (W32 400) (fun _ => iprop(True))) $$ []
    as -
  · iframe #
    iapply (srvBlockUpd_abort_free' Svc sc γ (W32 400) a.csub (W32 13) _ (W8 110) rfl
      (by decide) (by decide) (by decide) (by decide))
  (try wp_auto)
  icases Hrefuse with ⟨Hrefuse, -⟩
  iapply HΦ
  iframe
  ileft
  iframe
  ipureintro; rfl))

set_option maxHeartbeats 8000000 in
theorem grpc.serverTransport.operateHeaders.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_writeEarlyAbort : grpc.serverTransport.writeEarlyAbort.spec (GF := GF) (hG := hG))
    (wp_write : grpc.serverTransport.write.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.serverTransportStream.closeStream.spec (GF := GF) (hG := hG))
    (wp_newRecvQueue : grpc.newRecvQueue.spec (GF := GF) (hG := hG))
    (wp_modelChoose : grpc.modelChoose.spec (GF := GF) (hG := hG))
    (wp_modelChooseLength : grpc.modelChooseLength.spec (GF := GF) (hG := hG))
    (wp_isReservedHeader : grpc.isReservedHeader.spec (GF := GF) (hG := hG))
    (wp_isWhitelistedHeader : grpc.isWhitelistedHeader.spec (GF := GF) (hG := hG))
    (wp_decodeTimeout : grpc.decodeTimeout.spec (GF := GF) (hG := hG))
    (wp_decodeMetadataHeader : grpc.decodeMetadataHeaderE.spec (GF := GF) (hG := hG))
    (wp_appendReset : grpc.appendReset.spec (GF := GF) (hG := hG))
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG))
    (wp_ContentSubtype : grpcutil.ContentSubtype.spec (GF := GF) (hG := hG))
    (wp_New : status.NewNoDetails.spec (GF := GF) (hG := hG))
    (wp_Newf : status.NewfNoDetails.spec (GF := GF) (hG := hG))
    (wp_NewIncomingContext : metadata.NewIncomingContext.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : _root_.Perennial.time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_Stop : _root_.Perennial.time.Timer.Stop.spec (GF := GF) (hG := hG))
    (wp_WithTimeout : _root_.Perennial.context.WithTimeout.spec (GF := GF) (hG := hG))
    (wp_CtxErr : context.Err.spec (GF := GF) (hG := hG)) :
    grpc.serverTransport.operateHeaders.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps sc γ ctx cd fsl hs dq I E Qr Qd
  wp_start as ⟨#Ht, Hsp, #Hctx, Hfs, %Hlow, HI, HE, #Hlaw, Hrefuse⟩
  (try wp_auto)
  wp_apply (grpc.mem.wp_slice_range_ro (V := google_golang_org.grpc.headerField) _ fsl hs dq _
    (fun _ => iprop(∃ (w : w64) (h : google_golang_org.grpc.headerField), wireLen_ptr ↦ w ∗ hf_ptr ↦ h)))
    $$ Hfs [wireLen hf]
  · iexists _, _; iframe
  · imodintro
    iintro %i %x %hx ⟨%w, %h, wireLen, hf⟩ Hfs
    (try wp_auto)
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    (try wp_auto)
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iframe
  iintro ⟨%w, %h, wireLen, hf⟩ Hfs
  (try wp_auto)
  irename ctx => Hctxc
  wp_apply (wp_newRecvQueue I) $$ [HI] as %q #Hq
  · iframe
  wp_apply (wp_modelChooseLength w) as %hwl %Hhwl
  (try wp_auto)
  ihave %Hsnn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  wp_apply (wp_map_make2 (K := GoString) (V := GoSlice) _ go.string (go.GoType.SliceType go.string))
    as %mp Hm
  (try wp_auto)
  ipersist mdata
  ipersist s
  ipersist t
  ihave Hmd := mdOwn_empty mp $$ Hm
  wp_apply (grpc.wp_slice_range_rc (V := google_golang_org.grpc.headerField) _ fsl hs dq _
    (fun i => ohLoopInv «$r0_ptr» mp hf_ptr isGRPC_ptr contentType_ptr httpMethod_ptr timeoutSet_ptr
      timeout_ptr protocolError_ptr headerError_ptr (ohRun (hfPairs (hs.take i)))))
    $$ Hfs [hf isGRPC contentType contentSubtype clientAdvertisedCompressors recvCompress method httpMethod
      timeoutSet timeout protocolError headerError Hmd]
  · unfold ohLoopInv
    iexists _, _
    simp only [List.take_zero, hfPairs, List.map_nil, ohRun, List.foldl_nil, OHAcc.init]
    iframe
    isplitl []
    · unfold srvHerrIs; ileft; ipureintro; exact ⟨rfl, rfl⟩
    ipureintro; intro k vs h; cases h
  · imodintro
    iintro %i %x %hx HP Hfs
    rw [ohRun_take_succ hs i x hx]
    generalize ohRun (hfPairs (hs.take i)) = a
    have hxl : metadata.rawKeyLower x.Name' :=
      Hlow _ (List.mem_map.2 ⟨x, List.mem_of_getElem? hx, rfl⟩)
    unfold ohLoopInv
    icases HP with ⟨%h, %he, hf, isGRPC, contentType, contentSubtype, clientAdvertisedCompressors,
      recvCompress, method, httpMethod, timeoutSet, timeout, protocolError, headerError, Hhe, Hmd, %Hmdok⟩
    (try wp_auto)
    ihave #Hgu : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.grpcutil $$ []
    · iPkgInit
    wp_if_destruct
    · -- content-type
      have hk := Hif
      wp_apply wp_ContentSubtype
      (try wp_auto)
      cases Hif : (grpcutil.contentSubtypeOf x.Value').snd
      · -- invalid: contentType = v; break
        simp only [Bool.not_false]
        have hst : ohStep a (x.Name', x.Value') = { a with ctype := x.Value' } := by
          unfold ohStep; simp only [hk, ↓reduceIte]; simp_all
        (try wp_auto)
        rw [hst]
        simp only
        isplitl []
        · ipureintro; first | exact Or.inl trivial | exact Or.inr trivial | trivial | (left; rfl) | (right; rfl)
        iframe
        ipureintro; exact Hmdok
      · -- valid
        simp only [Bool.not_true]
        have hst : ohStep a (x.Name', x.Value') =
            { a with md := mdApp a.md x.Name' x.Value', csub := (grpcutil.contentSubtypeOf x.Value').1, isGRPC := true } := by
          unfold ohStep; simp only [hk, ↓reduceIte]; simp_all
        md_app x.Name' x.Value'
        (try wp_auto)
        rw [hst]
        simp only
        isplitl []
        · ipureintro; first | exact Or.inl trivial | exact Or.inr trivial | trivial | (left; rfl) | (right; rfl)
        iframe
        ipureintro; exact mdApp_ok _ _ _ hxl Hmdok
    · have hk1 := Hif
      wp_if_destruct
      · -- grpc-accept-encoding
        have hk := Hif
        md_app x.Name' x.Value'
        (try wp_auto)
        wp_if_destruct
        · -- an empty value: continue
          have hst : ohStep a (x.Name', x.Value') = { a with md := mdApp a.md x.Name' x.Value' } := by
            unfold ohStep; simp_all
          (try wp_auto)
          rw [hst]
          simp only
          isplitl []
          · ipureintro; first | exact Or.inl trivial | exact Or.inr trivial | trivial | (left; rfl) | (right; rfl)
          iframe
          ipureintro; exact mdApp_ok _ _ _ hxl Hmdok
        · have hv := Hif
          (try wp_auto)
          have hst : ohStep a (x.Name', x.Value') =
              { a with md := mdApp a.md x.Name' x.Value', cac := if a.cac = [] then x.Value' else a.cac ++ go!"," ++ x.Value' } := by
            unfold ohStep; simp_all
          by_cases hc : a.cac = []
          · simp only [hc, decide_true, Bool.not_true]
            (try wp_auto)
            rw [hst]
            simp only [hc, ↓reduceIte]
            isplitl []
            · ipureintro; first | exact Or.inl trivial | exact Or.inr trivial | trivial | (left; rfl) | (right; rfl)
            iframe
            ipureintro; exact mdApp_ok _ _ _ hxl Hmdok
          · simp only [hc, decide_false, Bool.not_false]
            (try wp_auto)
            rw [hst]
            simp only [hc, ↓reduceIte, List.append_assoc]
            isplitl []
            · ipureintro; first | exact Or.inl trivial | exact Or.inr trivial | trivial | (left; rfl) | (right; rfl)
            iframe
            ipureintro; exact mdApp_ok _ _ _ hxl Hmdok
      · have hk2 := Hif
        wp_if_destruct
        · -- grpc-encoding
          have hst : ohStep a (x.Name', x.Value') = { a with rcomp := x.Value' } := by
            unfold ohStep; simp_all
          (try wp_auto)
          oh_close
        · have hk3 := Hif
          wp_if_destruct
          · -- :method
            have hst : ohStep a (x.Name', x.Value') = { a with hmeth := x.Value' } := by
              unfold ohStep; simp_all
            (try wp_auto)
            oh_close
          · have hk4 := Hif
            wp_if_destruct
            · -- :path
              have hst : ohStep a (x.Name', x.Value') = { a with path := x.Value' } := by
                unfold ohStep; simp_all
              (try wp_auto)
              oh_close
            · have hk5 := Hif
              wp_if_destruct
              · -- grpc-timeout
                have hk := Hif
                (try wp_auto)
                wp_apply (wp_decodeTimeout x.Value') as %d %err ⟨%hd, #Hfe⟩
                (try wp_auto)
                obtain ⟨hdv, hiff⟩ := hd
                have hst0 : ohStep a (x.Name', x.Value') =
                    { a with tset := true, tmo := (grpcHdr.timeoutOf x.Value').getD (W64 0), herr := a.herr || (grpcHdr.timeoutOf x.Value').isNone } := by
                  unfold ohStep; simp_all
                cases err with
                | nil =>
                  have hsome : (grpcHdr.timeoutOf x.Value').isSome = true := hiff.1 rfl
                  have hst : ohStep a (x.Name', x.Value') =
                      { a with tset := true, tmo := (grpcHdr.timeoutOf x.Value').getD (W64 0) } := by
                    rw [hst0]; simp [Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hsome ⊢
                    obtain ⟨y, hy⟩ := hsome; simp [hy]
                  (try wp_auto)
                  subst hdv
                  oh_close
                | ok ii =>
                  have hnone : (grpcHdr.timeoutOf x.Value').isNone = true := by
                    cases h : grpcHdr.timeoutOf x.Value' with
                    | none => rfl
                    | some _ => exact absurd (hiff.2 (by simp [h])) (by intro h'; cases h')
                  (try wp_auto)
                  ihave #Hfe3 : iprop(⌜methodSet ii.ty !! go!"Format" = none ∧
                      methodSet ii.ty !! go!"Error" = some _root_.Perennial.fmt.noArgStringSig⌝ ∗
                      _root_.Perennial.fmt.stringMethodSpec ii go!"Error") $$ [Hfe]
                  · ihave #Hfe2 := fmtErrorOkOrNil_ne (GF := GF) (GoInterface.ok ii) (by intro h; cases h) $$ Hfe
                    unfold fmtErrorOk
                    iexact Hfe2
                  icases Hfe3 with ⟨%hF, #HE⟩
                  ihave #Harg := fmt.isArg_error ii hF.1 hF.2 $$ HE
                  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
                  · iPkgInit
                  wp_bind (App (Val (GoInstruction (CompositeLiteral
                    (go.SliceType go.any)))) (Val (LiteralValueV _)))
                  iapply wp_slice_literal (V := GoInterface) (t := go.any) [GoInterface.ok ii]
                  wp_auto
                  isplitl []
                  · ipureintro; rfl
                  iintro %asl ⟨Hasl, -⟩
                  wp_apply (wp_Newf (W32 13) _
                      [.lit go!"malformed grpc-timeout: ", .dir none _root_.Perennial.fmt.verb_v] _
                      [GoInterface.ok ii] [.method fun _ => True] (DFrac.own 1) (by fmt_encode) (by fmt_fits))
                    $$ [$Hasl] as %st ⟨%m, -, -, %hout, #Hst, #Hnd⟩
                  · iframe #
                    iapply BigSepL2.bigSepL2_nil.2; itrivial
                  obtain ⟨r, rfl⟩ : ∃ r, m = go!"malformed grpc-timeout: " ++ r := by
                    cases hout; exact ⟨_, rfl⟩
                  (try wp_auto)
                  subst hdv
                  rw [hst0]
                  simp only [hnone, Bool.or_true]
                  isplitl []
                  · ipureintro; first | exact Or.inl trivial | exact Or.inr trivial | trivial | (left; rfl) | (right; rfl)
                  iframe
                  isplitl []
                  · unfold srvHerrIs
                    iright
                    isplitl []
                    · ipureintro; rfl
                    iexists _, _
                    iframe #
                    ipureintro; rfl
                  ipureintro; exact Hmdok
              · have hk6 := Hif
                wp_if_destruct
                · -- connection
                  have hst : ohStep a (x.Name', x.Value') = { a with perr := true } := by
                    unfold ohStep; simp_all
                  (try wp_auto)
                  oh_close
                · have hk7 := Hif
                  (try wp_auto)
                  wp_apply (wp_isReservedHeader x.Name')
                  by_cases hr : grpcHdr.reservedHdr x.Name'
                  · simp only [hr, decide_true]
                    (try wp_auto)
                    wp_apply (wp_isWhitelistedHeader x.Name')
                    by_cases hw : x.Name' ∈ grpcHdr.whitelistedHdrs
                    · simp only [hw, decide_true, Bool.not_true]
                      (try wp_auto)
                      oh_decode
                    · simp only [hw, decide_false, Bool.not_false]
                      have hst : ohStep a (x.Name', x.Value') = a := by
                        unfold ohStep; simp_all
                      (try wp_auto)
                      oh_close
                  · simp only [hr, decide_false]
                    (try wp_auto)
                    oh_decode
  iintro HP Hfs
  rw [List.take_length]
  generalize ha : ohRun (hfPairs hs) = a
  unfold ohLoopInv
  icases HP with ⟨%h, %he, hf, isGRPC, contentType, contentSubtype, clientAdvertisedCompressors,
    recvCompress, method, httpMethod, timeoutSet, timeout, protocolError, headerError, Hhe, Hmd, %Hmdok⟩
  (try wp_auto)
  icases mdOwn_lookup mp a.md go!":authority" $$ Hmd with ⟨%ms, Hm, %Hla, Hback⟩
  wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mp ms go!":authority" (DFrac.own 1))
    $$ Hm as Hm
  ihave Hmd := Hback $$ Hm
  (try wp_auto)
  by_cases c1 : 1 < sint.Z ((ms !! go!":authority").getD (zero_val GoSlice)).len
  · rw [decide_eq_true (show sint.Z (W64 1) < _ from c1)]
    (try wp_auto)
    oh_abort1
  · rw [decide_eq_false (show ¬ sint.Z (W64 1) < _ from c1)]
    (try wp_auto)
    icases mdOwn_lookup mp a.md go!"host" $$ Hmd with ⟨%msh, Hm, %Hlh, Hback⟩
    wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mp msh go!"host"
      (DFrac.own 1)) $$ Hm as Hm
    ihave Hmd := Hback $$ Hm
    (try wp_auto)
    by_cases c2 : 1 < sint.Z ((msh !! go!"host").getD (zero_val GoSlice)).len
    · rw [decide_eq_true (show sint.Z (W64 1) < _ from c2)]
      (try wp_auto)
      oh_abort1
    · rw [decide_eq_false (show ¬ sint.Z (W64 1) < _ from c2)]
      (try wp_auto)
      cases hp : a.perr
      · (try wp_auto)
        cases hg : a.isGRPC
        · -- not gRPC: an early abort, 415
          (try wp_auto)
          ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
          · iPkgInit
          wp_bind (App (Val (GoInstruction (CompositeLiteral
            (go.SliceType go.any)))) (Val (LiteralValueV _)))
          iapply wp_slice_literal (V := GoInterface) (t := go.any) [_]
          wp_auto
          isplitl []
          · ipureintro; rfl
          iintro %asl ⟨Hasl, -⟩
          wp_apply (wp_Newf (W32 3) _
              [.lit go!"invalid gRPC request content-type ", .dir none _root_.Perennial.fmt.verb_q] _
              _ [.str a.ctype] (DFrac.own 1) (by fmt_encode) (by fmt_fits))
            $$ [Hasl] as %st ⟨%m, -, -, %hout, #Hst, #Hnd⟩
          · iframe Hasl
            iapply BigSepL2.bigSepL2_cons.2
            isplitl []
            · unfold _root_.Perennial.fmt.isArg; ipureintro; exact _root_.Perennial.fmt.StrArg.str _
            iapply BigSepL2.bigSepL2_nil.2; itrivial
          obtain ⟨rm, rfl⟩ : ∃ rm, m = go!"invalid gRPC request content-type " ++ rm := by
            cases hout; exact ⟨_, rfl⟩
          (try wp_auto)
          wp_apply (wp_writeEarlyAbort t Svc Ps sc γ a.csub st (W32 3) _ (W32 415)
            (fun _ => iprop(True))) $$ [] as -
          · iframe #
            iapply (srvBlockUpd_abort_free' Svc sc γ (W32 415) a.csub (W32 3) _ (W8 105) rfl
              (by decide) (by decide) (by decide) (by decide))
          (try wp_auto)
          icases Hrefuse with ⟨Hrefuse, -⟩
          iapply HΦ
          iframe
          ileft
          iframe
          ipureintro; rfl
        · (try wp_auto)
          unfold srvHerrIs
          icases Hhe with (⟨%hn, %hb⟩ | ⟨%hb, %m, %rm, #Hst, #Hnd, %hm⟩)
          · subst hn
            (try wp_auto)
            -- the `:authority`/`host` fix-up
            icases mdOwn_lookup mp a.md go!":authority" $$ Hmd with ⟨%msa, Hm, %Hla2, Hback⟩
            have hauth0 : (((a.md go!":authority").getD []).length = 0) ↔
                ((msa !! go!":authority").getD (zero_val GoSlice)).len = W64 0 := by
              obtain ⟨h1, -, h3⟩ := Hla2
              constructor
              · intro h; rw [h] at h1; word
              · intro h; rw [← h1, h]; rfl
            wp_bind (if: _ then _ else _)
            iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ mdOwn mp (ohFinalMd a.md))))
              $$ [Hm Hback]
            · wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mp msa go!":authority"
                (DFrac.own 1)) $$ Hm as Hm
              ihave Hmd := Hback $$ Hm
              (try wp_auto)
              by_cases hA : ((a.md go!":authority").getD []).length = 0
              · rw [decide_eq_true (hauth0.1 hA)]
                (try wp_auto)
                have hauth : a.md go!":authority" = none := by
                  cases h : a.md go!":authority" with
                  | none => rfl
                  | some vs =>
                    rw [h] at hA; simp only [Option.getD_some, List.length_eq_zero_iff] at hA
                    exact absurd hA (Hmdok _ _ h).1
                cases hhs : (a.md go!"host").isSome
                · have hnh : a.md go!"host" = none := by
                    cases h : a.md go!"host" with
                    | none => rfl
                    | some _ => rw [h] at hhs; cases hhs
                  icases mdOwn_lookup mp a.md go!"host" $$ Hmd with ⟨%msh2, Hm, %Hlh2, Hback⟩
                  wp_apply (wp_map_lookup2 go.string (go.GoType.SliceType go.string) mp msh2 go!"host"
                    (DFrac.own 1)) $$ Hm as Hm
                  ihave Hmd := Hback $$ Hm
                  rw [Hlh2.2.1, hhs]
                  (try wp_auto)
                  isplitl []
                  · ipureintro; rfl
                  rw [ohFinalMd_keep a.md hauth hnh]
                  iexact Hmd
                · icases mdOwn_move mp a.md go!":authority" go!"host" (by decide) hauth hhs $$ Hmd
                    with ⟨%msm, Hm, %hsm, Hback⟩
                  wp_apply (wp_map_lookup2 go.string (go.GoType.SliceType go.string) mp msm go!"host"
                    (DFrac.own 1)) $$ Hm as Hm
                  rw [hsm]
                  (try wp_auto)
                  wp_apply (wp_mapInsert go.string mp msm go!":authority" _) $$ Hm as Hm
                  (try wp_auto)
                  wp_apply (wp_mapDelete_underlying (t := google_golang_org.grpc.metadata.MD.ty) mp _ go!"host")
                    $$ Hm as Hm
                  ihave Hmd := Hback $$ Hm
                  (try wp_auto)
                  isplitl []
                  · ipureintro; rfl
                  rw [ohFinalMd_move a.md a.md hauth hhs]
                  iexact Hmd
              · rw [decide_eq_false (fun h => hA (hauth0.2 h))]
                (try wp_auto)
                icases mdOwn_delete mp a.md go!"host" $$ Hmd with ⟨%msd, Hm, Hback⟩
                wp_apply (wp_mapDelete_underlying (t := google_golang_org.grpc.metadata.MD.ty) mp _ go!"host")
                  $$ Hm as Hm
                ihave Hmd := Hback $$ Hm
                (try wp_auto)
                isplitl []
                · ipureintro; rfl
                rw [ohFinalMd_del a.md hA]
                iexact Hmd
            iintro %v ⟨%hv, Hmd⟩
            subst hv
            (try wp_auto)
            -- no `:authority` left: an early abort, 400
            icases mdOwn_lookup mp (ohFinalMd a.md) go!":authority" $$ Hmd with ⟨%msf, Hm, %Hlf, Hback⟩
            wp_apply (wp_map_lookup1 go.string (go.GoType.SliceType go.string) mp msf go!":authority"
              (DFrac.own 1)) $$ Hm as Hm
            ihave Hmd := Hback $$ Hm
            (try wp_auto)
            have hfin0 : ((((ohFinalMd a.md) go!":authority").getD []).length = 0) ↔
                ((msf !! go!":authority").getD (zero_val GoSlice)).len = W64 0 := by
              obtain ⟨h1, -, h3⟩ := Hlf
              constructor
              · intro h; rw [h] at h1; word
              · intro h; rw [← h1, h]; rfl
            by_cases hF : (((ohFinalMd a.md) go!":authority").getD []).length = 0
            · rw [decide_eq_true (hfin0.1 hF)]
              (try wp_auto)
              wp_apply (wp_New (W32 13) go!"no host or :authority header present") as %st ⟨#Hst, #Hnd⟩
              (try wp_auto)
              wp_apply (wp_writeEarlyAbort t Svc Ps sc γ a.csub st (W32 13) _ (W32 400)
                (fun _ => iprop(True))) $$ [] as -
              · iframe #
                iapply (srvBlockUpd_abort_free' Svc sc γ (W32 400) a.csub (W32 13) _ (W8 110) rfl
                  (by decide) (by decide) (by decide) (by decide))
              (try wp_auto)
              icases Hrefuse with ⟨Hrefuse, -⟩
              iapply HΦ
              iframe
              ileft
              iframe
              ipureintro; rfl
            rw [decide_eq_false (fun h => hF (hfin0.2 h))]
            (try wp_auto)
            -- the stream's context
            ihave #Hcp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
            · iPkgInit
            wp_bind (if: _ then _ else _)
            iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
                ∃ (ctx' : GoInterfaceOk) (cd' : _root_.Perennial.context.ContextDesc (IProp GF)) (cf : GoFunc),
                  structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" «$r0_ptr» ↦
                    GoInterface.ok ctx' ∗
                  structFieldRef google_golang_org.grpc.serverTransportStream go!"cancel" «$r0_ptr» ↦ cf ∗
                  _root_.Perennial.context.isContext ctx' cd' ∗
                  _root_.Perennial.context.ctxValueFrom ctx ctx' ∗ cancelFnOk cf ∗
                  ctx_ptr ↦ GoInterface.ok ctx ∗ timeout_ptr ↦ a.tmo)))
              $$ [ctx cancel Hctxc timeout]
            · cases a.tset
              · (try wp_auto)
                wp_apply (_root_.Perennial.context.wp_WithCancel_ctx ctx cd iprop(True)) $$ []
                  as %ctx' %γ' %cf ⟨#Hcf, #Hctx', -, #Hvf⟩
                · iframe #
                (try wp_auto)
                isplitl []
                · ipureintro; rfl
                iexists ctx', _, cf
                iframe
                iframe #
                unfold cancelFnOk _root_.Perennial.context.cancelSpec
                imodintro
                iintro %Φ' HΦ'
                iapply Hcf
                · imodintro; itrivial
                inext; iintro -; iexact HΦ'
              · (try wp_auto)
                wp_apply (wp_WithTimeout ctx cd _) $$ []
                  as %ctx' %γ' %cf %dl ⟨#Hcf, #Hctx', #Hvf⟩
                · iframe #
                (try wp_auto)
                isplitl []
                · ipureintro; rfl
                iexists ctx', _, cf
                iframe
                iframe #
                unfold cancelFnOk
                imodintro
                iintro %Φ' HΦ'
                iapply Hcf
                · itrivial
                inext; iintro -; iexact HΦ'
            iintro %v ⟨%hv, %ctx', %cd', %cf, ctx, cancel, #Hctx', #Hvf, #Hcf, Hctxc, timeout⟩
            subst hv
            (try wp_auto)
            -- the metadata, frozen, in the context when not empty
            ihave #Hmp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata $$ []
            · iPkgInit
            have hfok := ohFinalMd_ok a.md Hmdok
            wp_bind (if: _ then _ else _)
            iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
                ∃ ci : GoInterfaceOk,
                  structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" «$r0_ptr» ↦
                    GoInterface.ok ci ∗ srvCtxIs ctx ci (ohFinalMd a.md) ∗
                  □ (∀ Φ' : val → IProp GF, ▷ (∀ err : GoInterface, Φ' #err) -∗
                    WP (App (Val #(methods ci.ty go!"Err" ci.v)) (Val #())) {{ Φ' }}))))
              $$ [ctx Hmd]
            · iunfold mdOwn at Hmd
              icases Hmd with ⟨%msF, Hm, Hb, %Hdom⟩
              wp_apply (wp_map_len_lt (t := google_golang_org.grpc.metadata.MD.ty) mp msF (DFrac.own 1))
                $$ Hm as ⟨Hm, %Hsz⟩
              ihave #HErr := wp_CtxErr ctx' cd' .Unknown $$ Hctx'
              by_cases h0 : GMap.size msF = 0
              · rw [h0]
                (try wp_auto)
                isplitl []
                · ipureintro; rfl
                iexists ctx'
                iframe
                isplitl []
                · unfold srvCtxIs
                  iexists ctx', cd'
                  iframe #
                  ileft; ipureintro
                  refine ⟨rfl, fun k => ?_⟩
                  have := Hdom k
                  rw [GMap.map_size_empty_inv msF h0, GMap.lookup_empty] at this
                  cases h : ohFinalMd a.md k with
                  | none => rfl
                  | some _ => rw [h] at this; cases this
                imodintro
                iintro %Φ' HΦ'
                iapply HErr
                · itrivial
                inext
                iintro %err - -
                iapply HΦ'
              · rw [decide_eq_true (show sint.Z (W64 0) < sint.Z (W64 (GMap.size msF : Int)) by
                  have : 0 < GMap.size msF := Nat.pos_of_ne_zero h0
                  word)]
                ihave Hmd : mdOwn mp (ohFinalMd a.md) $$ [Hm Hb]
                · unfold mdOwn; iexists msF; iframe; ipureintro; exact Hdom
                imod (mdOwn_freeze mp (ohFinalMd a.md) hfok) $$ Hmd with #Hfz
                (try wp_auto)
                wp_apply (wp_NewIncomingContext ctx' mp) as %qv ⟨#Hqf, #Hqk, #Hqv⟩
                (try wp_auto)
                isplitl []
                · ipureintro; rfl
                iexists ⟨go.GoType.PointerType _root_.Perennial.context.valueCtx.ty, #qv⟩
                iframe
                isplitl []
                · unfold srvCtxIs
                  iexists ctx', cd'
                  iframe #
                  iright
                  (try iexists qv, _)
                  (try iframe #)
                  ipureintro; rfl
                imodintro
                iintro %Φ' HΦ'
                iapply (_root_.Perennial.context.wp_valueCtx_Err qv ctx' Φ') $$ Hqf
                iapply HErr
                · itrivial
                inext
                iintro %err - -
                iapply HΦ'
            iintro %v ⟨%hv, %ci, ctx, #Hci, #HErr⟩
            subst hv
            (try wp_auto)
            -- under `t.mu`
            ihave #HtS : srvTransIs t Svc Ps sc γ $$ []
            · iexact Ht
            iunfold srvTransIs at Ht
            icases Ht with ⟨%dch, %γd, #Hconn, #Hca, #Hcis, #Hpeer, #Hmx, #Hstf, #Hdone, #Hdbc, #Hwmu,
              #Hmu, #Hsk⟩
            ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
            · iPkgInit
            icases Hmu with ⟨%γHmu, #Hmu⟩
            wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
            iunfold srvConnLk at HR
            icases HR with ⟨%dr, %cl, %sp, Hdr, Hcl, Hstr, Hspc, Hbc, Hsps⟩
            ihave %Hsp0 := dghostVar_agree _ _ _ _ _ $$ Hsp Hspc
            subst Hsp0
            (try wp_auto)
            cases cl
            · (try wp_auto)
              wp_bind (if: _ then #true else _)
              iapply (wp_wand (Φ := fun v => iprop(∃ b : Bool, ⌜v = #b⌝)))
              · cases dr
                · (try wp_auto)
                  wp_apply wp_modelChoose as %b -
                  iexists b; ipureintro; rfl
                · (try wp_auto)
                  iexists true; ipureintro; rfl
              iintro %v ⟨%b, %hv⟩
              subst hv
              cases b
              · (try wp_auto)
                by_cases hpost : a.hmeth = go!"POST"
                · rw [decide_eq_true hpost]
                  (try wp_auto)
                  wp_apply (HErr) as %err
                  (try wp_auto)
                  cases err with
                  | nil =>
                    (try wp_auto)
                    -- the stream's locks
                    imod (sync.init_Mutex (GF := GF) (srvStateLk «$r0_ptr» E) ⊤
                      (structFieldRef google_golang_org.grpc.serverTransportStream go!"mu" «$r0_ptr»))
                      $$ mu [state HE] with #Hsmu
                    · inext
                      iunfold srvStateLk
                      iexists 0
                      iframe state
                      rw [show (0 : w32) = W32 0 by word]
                      iexact HE
                    imod (sync.init_Mutex (GF := GF) (srvHdrLk «$r0_ptr») ⊤
                      (structFieldRef google_golang_org.grpc.serverTransportStream go!"hdrMu" «$r0_ptr»))
                      $$ hdrMu [header trailer headerSent] with #Hhmu
                    · inext
                      iunfold srvHdrLk
                      iexists false
                      iframe
                    ipersist recv
                    wp_bind (if: _ then _ else _)
                    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ srvStreamHIE «$r0_ptr» I E)))
                      $$ [cancel timeout]
                    · cases htset : a.tset
                      · ipersist cancel
                        (try wp_auto)
                        isplitl []
                        · ipureintro; rfl
                        iunfold srvStreamHIE
                        iexists q, cf
                        iframe #
                      · -- the deadline's timer (E1)
                        irename cancel => Hcanf
                        (try wp_auto)
                        wp_apply chan.wp_make1 (V := Unit) as %uch %γu ⟨#Huch, %_, Hoc⟩
                        imod alloc_broadcast_chan (E := ⊤) (srvStreamHIE «$r0_ptr» I E) γu uch $$ Huch Hoc
                          with Hbcu
                        icases ownBroadcastChan_open _ _ _ _ $$ Hbcu with ⟨%γbi, #Hbint, Hbown⟩
                        ihave #Hbcuu := ownBroadcastChan_close uch γu (srvStreamHIE «$r0_ptr» I E) .Unknown γbi
                          $$ [Hbint]
                        · dsimp only; iframe Hbint
                        ihave Hbcu := ownBroadcastChan_close uch γu (srvStreamHIE «$r0_ptr» I E) .Pending γbi
                          $$ [Hbint Hbown]
                        · iframe Hbint Hbown
                        (try wp_auto)
                        ipersist cancelUpdated
                        ihave #Hci0 := _root_.Perennial.context.isInit_access $$ Hcp
                        icases Hci0 with ⟨-, -, -, -, -, -, #Hdet, -⟩
                        ihave #Hce := _root_.Perennial.context.isCtxErr_of_DeadlineExceeded _ $$ Hcp Hdet
                        ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
                        · iPkgInit
                        wp_apply (wp_AfterFunc a.tmo _) $$ [] as %tm #Htm
                        · -- the callback: once the cancel function is stored, end the stream, CANCEL
                          (try wp_auto)
                          wp_bind (App (Val (chan.receive _)) (Val #uch))
                          wp_apply_core chan.wp_receive (V := Unit) uch γu $$ Huch
                          iintro -
                          iapply broadcast_chan_receive uch γu (srvStreamHIE «$r0_ptr» I E) _ .Unknown $$ Hbcuu
                          iintro ⟨#HQ, -⟩
                          (try wp_auto)
                          wp_apply (wp_contextErr _) as %e ⟨%he, -, -⟩
                          · iframe #
                          ihave #HQH := srvStreamHIE_H «$r0_ptr» I E $$ HQ
                          wp_apply (wp_closeStream «$r0_ptr» e) $$ []
                          · iframe #
                            ipureintro; exact he.1
                          (try wp_auto)
                          simp only [google_golang_org.grpc.errCodeCancel]
                          wp_apply (wp_appendReset slice.nil [] (W32 8)) $$ [] as %rb ⟨Hrb, -⟩
                          · iframe #
                            isplitl []
                            · iapply ownSlice_nil
                            · iapply ownSliceCap_nil
                          rw [List.nil_append]
                          wp_apply (wp_write t Svc Ps sc γ rb (DFrac.own 1) (.reset 8) iprop(True))
                            $$ [Hrb] as %werr ⟨-, -, -⟩
                          · iframe #
                            iframe Hrb
                            isplitl []
                            · ipureintro; show (8 : Nat) < 2 ^ 32; decide
                            ihave Hu := srvFrameUpd_reset_free Svc sc γ 8 (by decide)
                            iunfold srvFrameUpd at Hu
                            iexact Hu
                          (try wp_auto)
                          ipureintro; first | rfl | trivial
                        (try wp_auto)
                        ipersist timer
                        (try wp_auto)
                        ipersist cancel
                        (try wp_auto)
                        ipersist Hcanf
                        ihave #HQ : srvStreamHIE «$r0_ptr» I E $$ []
                        · iunfold srvStreamHIE
                          iexists q, _
                          iframe #
                          unfold cancelFnOk
                          imodintro
                          iintro %Φ' HΦ'
                          (try wp_call)
                          (try wp_auto)
                          (try iunfold cancelFnOk at Hcf)
                          wp_apply Hcf
                          (try wp_auto)
                          wp_apply (wp_Stop tm) $$ [] as %b -
                          · iright; iexact Htm
                          (try wp_auto)
                          iexact HΦ'
                        wp_apply (wp_broadcast_chan_close uch γu (srvStreamHIE «$r0_ptr» I E)) $$ [Hbcu]
                          as -
                        · iframe Hbcu
                          iexact HQ
                        (try wp_auto)
                        isplitl []
                        · ipureintro; rfl
                        iexact HQ
                    iintro %v ⟨%hv, #HHIE⟩
                    subst hv
                    (try wp_auto)
                    imod dghostVar_update_halves «$r0_ptr» γ.sp Loc.null Loc.null $$ Hsp Hspc with ⟨Hsp, Hspc⟩
                    ihave #HH := srvStreamHIE_H «$r0_ptr» I E $$ HHIE
                    wp_apply wp_Unlock $$ [$Hmu $Hlk Hdr Hcl Hstr Hspc Hbc]
                    · inext
                      iunfold srvConnLk
                      iexists dr, false, «$r0_ptr»
                      iframe
                      iright; iexact HH
                    (try wp_auto)
                    icases Hrefuse with ⟨Hrefuse, -⟩
                    iapply HΦ
                    iframe Hfs
                    iright
                    isplitl []
                    · ipureintro
                      refine ⟨rfl, hg, hp, hb, hpost⟩
                    iframe Hsp HHIE Hrefuse
                    unfold srvStreamOwn
                    iexists ci, hwl
                    iframe
                    iframe #
                    ipureintro; exact Hhwl
                  | ok eii =>
                    -- the deadline already passed: an early abort, 200
                    (try wp_auto)
                    wp_apply wp_Unlock $$ [$Hmu $Hlk Hdr Hcl Hstr Hspc Hbc Hsps]
                    · inext
                      iunfold srvConnLk
                      iexists dr, false, Loc.null
                      iframe
                    (try wp_auto)
                    ihave #Hci0 := _root_.Perennial.context.isInit_access $$ Hcp
                    icases Hci0 with ⟨-, -, -, -, -, -, #Hdet, -⟩
                    (try wp_auto)
                    rw [method_unfold (t := _root_.Perennial.context.deadlineExceededError.ty) (m := go!"Error")]
                    (try wp_auto)
                    wp_apply (wp_New (W32 4) _) as %st ⟨#Hst, #Hnd⟩
                    (try wp_auto)
                    wp_apply (wp_writeEarlyAbort t Svc Ps sc γ a.csub st (W32 4) _ (W32 200)
                      (fun _ => iprop(True))) $$ [] as -
                    · iframe #
                      iapply (srvBlockUpd_abort_free' Svc sc γ (W32 200) a.csub (W32 4) _ (W8 99) rfl
                        (by decide) (by decide) (by decide) (by decide))
                    (try wp_auto)
                    iunfold cancelFnOk at Hcf
                    wp_apply Hcf
                    (try wp_auto)
                    icases Hrefuse with ⟨Hrefuse, -⟩
                    iapply HΦ
                    iframe
                    ileft
                    iframe
                    ipureintro; rfl
                · -- not POST: an early abort, 405
                  rw [decide_eq_false hpost]
                  (try wp_auto)
                  wp_apply wp_Unlock $$ [$Hmu $Hlk Hdr Hcl Hstr Hspc Hbc Hsps]
                  · inext
                    iunfold srvConnLk
                    iexists dr, false, Loc.null
                    iframe
                  (try wp_auto)
                  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
                  · iPkgInit
                  wp_bind (App (Val (GoInstruction (CompositeLiteral
                    (go.SliceType go.any)))) (Val (LiteralValueV _)))
                  iapply wp_slice_literal (V := GoInterface) (t := go.any) [_]
                  wp_auto
                  isplitl []
                  · ipureintro; rfl
                  iintro %asl ⟨Hasl, -⟩
                  wp_apply (wp_Sprintf _
                      [.lit go!"Received a HEADERS frame with :method ", .dir none _root_.Perennial.fmt.verb_q,
                        .lit go!" which should be POST"] _ _
                      [.str a.hmeth] (DFrac.own 1) (by fmt_encode) (by fmt_fits)) $$ [Hasl] as %msg ⟨-, -, %hout⟩
                  · iframe Hasl
                    iapply BigSepL2.bigSepL2_cons.2
                    isplitl []
                    · unfold _root_.Perennial.fmt.isArg; ipureintro; exact _root_.Perennial.fmt.StrArg.str _
                    iapply BigSepL2.bigSepL2_nil.2; itrivial
                  obtain ⟨rm, rfl⟩ : ∃ rm, msg = go!"Received a HEADERS frame with :method " ++ rm := by
                    cases hout; exact ⟨_, rfl⟩
                  (try wp_auto)
                  wp_apply (wp_New (W32 13) _) as %st ⟨#Hst, #Hnd⟩
                  (try wp_auto)
                  wp_apply (wp_writeEarlyAbort t Svc Ps sc γ a.csub st (W32 13) _ (W32 405)
                    (fun _ => iprop(True))) $$ [] as -
                  · iframe #
                    iapply (srvBlockUpd_abort_free' Svc sc γ (W32 405) a.csub (W32 13) _ (W8 82) rfl
                      (by decide) (by decide) (by decide) (by decide))
                  (try wp_auto)
                  iunfold cancelFnOk at Hcf
                  wp_apply Hcf
                  (try wp_auto)
                  icases Hrefuse with ⟨Hrefuse, -⟩
                  iapply HΦ
                  iframe
                  ileft
                  iframe
                  ipureintro; rfl
              · -- the refusal: REFUSED_STREAM, with the caller's update
                (try wp_auto)
                wp_apply wp_Unlock $$ [$Hmu $Hlk Hdr Hcl Hstr Hspc Hbc Hsps]
                · inext
                  iunfold srvConnLk
                  iexists dr, false, Loc.null
                  iframe
                (try wp_auto)
                iunfold cancelFnOk at Hcf
                wp_apply Hcf
                (try wp_auto)
                ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
                · iPkgInit
                simp only [google_golang_org.grpc.errCodeRefusedStream]
                wp_apply (wp_appendReset slice.nil [] (W32 7)) $$ [] as %rb ⟨Hrb, -⟩
                · iframe #
                  isplitl []
                  · iapply ownSlice_nil
                  · iapply ownSliceCap_nil
                rw [List.nil_append]
                wp_apply (wp_write t Svc Ps sc γ rb (DFrac.own 1) (.reset 7) Qr)
                  $$ [Hrb Hrefuse] as %werr ⟨-, HQr, -⟩
                · iframe #
                  iframe Hrb
                  isplitl []
                  · ipureintro; show (7 : Nat) < 2 ^ 32; decide
                  icases Hrefuse with ⟨-, Hrefuse⟩
                  iunfold srvFrameUpd at Hrefuse
                  simp only [errCodeRefusedStream]
                  iexact Hrefuse
                (try wp_auto)
                iapply HΦ
                iframe
                ileft
                iframe
                ipureintro; rfl
            · -- closed: nothing written
              (try wp_auto)
              wp_apply wp_Unlock $$ [$Hmu $Hlk Hdr Hcl Hstr Hspc Hbc Hsps]
              · inext
                iunfold srvConnLk
                iexists dr, true, Loc.null
                iframe
              (try wp_auto)
              iunfold cancelFnOk at Hcf
              wp_apply Hcf
              (try wp_auto)
              icases Hrefuse with ⟨Hrefuse, -⟩
              iapply HΦ
              iframe
              ileft
              iframe
              ipureintro; rfl
          · -- a header error: an early abort, 400
            ihave %Hnn := status.statusAt_nonnull he (W32 13) m $$ Hst
            rw [decide_eq_false Hnn]
            (try wp_auto)
            wp_apply (wp_writeEarlyAbort t Svc Ps sc γ a.csub he (W32 13) m (W32 400)
              (fun _ => iprop(True))) $$ [] as -
            · iframe #
              iapply (srvBlockUpd_abort_free' Svc sc γ (W32 400) a.csub (W32 13) m (W8 109)
                (by rw [hm]; rfl) (by decide) (by decide) (by decide) (by decide))
            (try wp_auto)
            icases Hrefuse with ⟨Hrefuse, -⟩
            iapply HΦ
            iframe
            ileft
            iframe
            ipureintro; rfl
      · -- protocolError: a PROTOCOL_ERROR reset
        (try wp_auto)
        ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
        · iPkgInit
        simp only [google_golang_org.grpc.errCodeProtocol]
        wp_apply (wp_appendReset slice.nil [] (W32 1)) $$ [] as %rb ⟨Hrb, -⟩
        · iframe #
          isplitl []
          · iapply ownSlice_nil
          · iapply ownSliceCap_nil
        rw [List.nil_append]
        wp_apply (wp_write t Svc Ps sc γ rb (DFrac.own 1) (.reset (uint.nat (W32 1))) iprop(True))
          $$ [Hrb] as %werr ⟨-, -, -⟩
        · iframe #
          iframe
          isplitl []
          · ipureintro; show uint.nat (W32 1) < 2 ^ 32; decide
          ihave Hu := srvFrameUpd_reset_free Svc sc γ (uint.nat (W32 1)) (by decide)
          iunfold srvFrameUpd at Hu
          iexact Hu
        (try wp_auto)
        icases Hrefuse with ⟨Hrefuse, -⟩
        iapply HΦ
        iframe
        ileft
        iframe
        ipureintro; rfl

end proof

end EtcdGrove
end Perennial
