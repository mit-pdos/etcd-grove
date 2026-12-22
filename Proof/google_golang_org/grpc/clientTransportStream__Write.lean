/-
The proof of `grpc.clientTransportStream.Write`
(`Spec/google_golang_org/grpc/clientTransportStream__Write.lean`): under `s.mu`, the state check (and,
with `Last`, the caller's update to `streamWriteDone`); the bytes (`appendData` of `hdr` and the
materialized `data`, `append` of the close frame: `cliWriteBytes`); under `s.wmu`, the counters
moved on and the `Write`'s accessor (`cliWire_write_acc`), a failed write closing the connection
there; then, on failure, `transportFailure`'s status and `closeStream`, as `readFailed`'s proof.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__Write
public import Spec.google_golang_org.grpc.clientTransportStream__closeStream
public import Spec.google_golang_org.grpc.transportFailure
public import Spec.google_golang_org.grpc.appendData
public import Spec.google_golang_org.grpc.mem.BufferSlice__Len
public import Spec.google_golang_org.grpc.mem.BufferSlice__Materialize
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import Net.Proof.net.OpErrorMsg
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.fmt.Sprintf
public import Proof.fmt.SprintfPure

@[expose] public section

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
variable [package_sem : google_golang_org.grpc.Assumptions] [net_sem : net.Assumptions]
variable [ist_sem : google_golang_org.grpc.internal.status.Assumptions]

theorem grpc.clientTransportStream.Write.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Len : grpc.mem.BufferSlice__Len.spec (GF := GF) (hG := hG))
    (wp_Materialize : grpc.mem.BufferSlice__Materialize.spec (GF := GF) (hG := hG))
    (wp_appendData : grpc.appendData.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG))
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_transportFailure : grpc.transportFailure.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.clientTransportStream.closeStream.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.Write.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I hdr dqh data k chunks op dqo last up o L
  -- an `*OpError`'s methods `fmt` looks for: `Error`, no `Format`
  have hopF : methodSet (go.GoType.PointerType net.OpError.ty) !! go!"Format" = none := by
    have h := go.MethodSetIs.method_set_is (t := go.GoType.PointerType net.OpError.ty) go!"Format"
    simpa [go.methodSetLookup] using h
  have hopE : methodSet (go.GoType.PointerType net.OpError.ty) !! go!"Error" =
      some _root_.Perennial.fmt.noArgStringSig := by
    have h := go.MethodSetIs.method_set_is (t := go.GoType.PointerType net.OpError.ty) go!"Error"
    simpa [go.methodSetLookup, _root_.Perennial.fmt.noArgStringSig] using h
  wp_start as ⟨#Hs, #Hhd, Hup, Hcw, Hop, Hdata, Hmsg, #HF, HUl, HUf⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, ⟨%xsd, #Hsd, -⟩, -⟩
  ihave #HsH : (cliStreamH s cs Svc Pc fs κ ent γ E I : IProp GF) $$ []
  · iexact Hs
  iunfold cliStreamH at Hs
  icases Hs with ⟨%γc, %addrs, %ics, %dopts, %Ok, #Hcc, #Hconn, #Hctx, #Hmeth, #Hmax, #Hrecv,
    #Hhch, #Hdch, #Hca, #Hcis, #Hq, #Hcore, #Hbh, #Hbd, #Hwmu, #Hmu⟩
  iunfold cliStateMu at Hmu
  ihave %hop := typedPointsto_not_null _ _ _ $$ Hop
  iStructNamed Hop
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold cliStateLk at HR
  icases HR with ⟨%σ, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hch, HE⟩
  rw [show google_golang_org.grpc.streamActive = #(W32 0) from rfl,
    show google_golang_org.grpc.streamWriteDone = #(W32 1) from rfl]
  by_cases hact : σ.state = W32 0
  case neg =>
    -- not active: `errStreamDone`, nothing changed
    cases last
    all_goals (try wp_auto)
    all_goals rw [decide_eq_false hact]
    all_goals (try wp_auto)
    all_goals (wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
               · inext; iunfold cliStateLk; iexists σ; dsimp only; iframe)
    all_goals (try wp_auto)
    all_goals (ihave Hop : (op ↦{dqo} google_golang_org.grpc.writeOptions.mk _ : IProp GF) $$ [Last]
               · iapply typedPointsto_combine _ _ _ hop
                 simp only [TypedPointsto.typedPointstoDef]
                 iframe Last)
    all_goals iapply HΦ
    all_goals iframe Hop Hdata
    all_goals rcases o with _ | ⟨bs, m⟩
    all_goals (first
      | (icases Hmsg with ⟨Hh, -⟩
         isplitl [Hh]
         · iexact Hh)
      | (isplitr; · itrivial))
    all_goals (ileft; iframe Hsd Hup Hcw)
  -- active: with `Last`, the state becomes `streamWriteDone`
  have h03 : ((W32 0 : w32) = W32 3) ↔ False := by decide
  have h13 : ((W32 1 : w32) = W32 3) ↔ False := by decide
  cases hl : last
  all_goals (try wp_auto)
  all_goals rw [decide_eq_true hact]
  all_goals (try wp_auto)
  all_goals (try simp only [Bool.false_eq_true, ↓reduceIte])
  all_goals (first
    | (imod HUl $$ %σ %hact HE with HE
       wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
       · inext
         iunfold cliStateLk
         iexists { σ with state := W32 1 }
         dsimp only
         iunfold cliChans at Hch
         iunfold cliChans
         simp only [hact, h03, h13, ↓reduceIte]
         iframe)
    | (wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
       · inext; iunfold cliStateLk; iexists σ; dsimp only; iframe))
  all_goals (try wp_auto)
  all_goals rcases ho : o with _ | ⟨bs, m⟩
  -- the message's data frame (`appendData`), or nothing
  icases Hmsg with %hmsg
  obtain ⟨rfl, hfl⟩ := hmsg
  simp only [decide_true, Bool.not_true]
  (try wp_auto)
  rw [method_unfold (t := go.GoType.PointerType google_golang_org.grpc.mem.BufferSlice.ty) (m := go!"Len")]
  (try wp_auto)
  wp_apply wp_Len data k chunks $$ Hdata as Hdata
  rw [hfl]
  (try wp_auto)
  ihave HB0 : (zero_val GoSlice ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave HC0 : (ownSliceCap w8 (zero_val GoSlice) (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_nil
  all_goals (first
    | (icases Hmsg with ⟨Hh, %hflat⟩
       ihave %hhl := ownSlice_len _ _ _ $$ Hh
       have hnn : hdr ≠ slice.nil := by
         rintro rfl
         simp [grpcMsgHdr, be32_length, slice.nil] at hhl
         exact absurd hhl (by decide)
       rw [decide_eq_false hnn]
       simp only [Bool.not_false]
       (try wp_auto)
       ihave %hbs : ⌜bs.length < 2 ^ 32⌝ $$ []
       · iunfold cliWriteFacts at HF
         icases HF with ⟨⟨%h, -⟩, -⟩
         ipureintro; exact h.1
       rw [method_unfold (t := go.GoType.PointerType google_golang_org.grpc.mem.BufferSlice.ty)
         (m := go!"Materialize")]
       (try wp_auto)
       wp_apply wp_Materialize data k chunks (by rw [hflat]; omega) $$ Hdata as %out ⟨Hdata, Hout, -⟩
       (try wp_auto)
       ihave HN0 : (zero_val GoSlice ↦* ([] : List w8) : IProp GF) $$ []
       · iapply ownSlice_nil
       ihave HN1 : (ownSliceCap w8 (zero_val GoSlice) (DFrac.own 1) : IProp GF) $$ []
       · iapply ownSliceCap_nil
       wp_apply wp_appendData (zero_val GoSlice) [] hdr (grpcMsgHdr bs) dqh out chunks.flatten
           (DFrac.own 1) $$ [$HN0 $HN1 $Hh $Hout] as %r ⟨HB0, HC0, Hh, -⟩
       (try wp_auto))
    | (icases Hmsg with %hmsg
       obtain ⟨rfl, hfl⟩ := hmsg
       simp only [decide_true, Bool.not_true]
       (try wp_auto)
       rw [method_unfold (t := go.GoType.PointerType google_golang_org.grpc.mem.BufferSlice.ty) (m := go!"Len")]
       (try wp_auto)
       wp_apply wp_Len data k chunks $$ Hdata as Hdata
       rw [hfl]
       (try wp_auto)
       ihave HB0 : (zero_val GoSlice ↦* ([] : List w8) : IProp GF) $$ []
       · iapply ownSlice_nil
       ihave HC0 : (ownSliceCap w8 (zero_val GoSlice) (DFrac.own 1) : IProp GF) $$ []
       · iapply ownSliceCap_nil)
    | skip)
  -- the close frame (`Last`)
  all_goals (first
    | (wp_apply (wp_slice_literal (V := w8) (l := closeFrame)); isplitr; (· ipureintro; rfl)
       iintro %csl ⟨Hcsl, -⟩
       (try wp_auto)
       wp_apply (wp_slice_append (V := w8) _ _ _ closeFrame (DFrac.own 1)) $$ [$HB0 $HC0 $Hcsl]
         as %b2 ⟨HB0, HC0, -⟩
       (try wp_auto))
    | skip)
  -- the bytes, as `cliWriteBytes`
  all_goals (ihave HB := cl_ownSlice_restate _ _ (cliWriteBytes (Option.map Prod.fst o) last) $$ HB0)
  all_goals (ispecialize HB $$ %(by
    rw [ho, hl]
    first
      | simp [cliWriteBytes, dataFrame, hflat]
      | simp [cliWriteBytes]))
  all_goals (ihave #HF' : cliWriteFacts κ ent up o last L $$ []
             · rw [ho, hl]; iexact HF)
  all_goals (ihave Hop : (op ↦{dqo} google_golang_org.grpc.writeOptions.mk _ : IProp GF) $$ [Last]
             · iapply typedPointsto_combine _ _ _ hop
               simp only [TypedPointsto.typedPointstoDef]
               iframe Last)
  -- under `s.wmu`: the counters moved on, the `Write`'s accessor
  all_goals ihave #Hpoll := _root_.Perennial.net.connAt_poll _ _ _ _ _ _ $$ Hca
  all_goals ihave ⟨%edl, #Hed⟩ := internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
  all_goals ihave #Hsys := _root_.Perennial.net.connAt_errnoOk _ _ _ _ _ _ $$ Hca
  all_goals (try wp_auto)
  all_goals icases Hwmu with ⟨%γHwmu, #Hwmu⟩
  all_goals (wp_apply wp_Lock $$ [$Hwmu] as ⟨Hwlk, HW⟩)
  all_goals iunfold cliWireLk at HW
  all_goals icases HW with ⟨%W, %upL, %cwL, Hsend, HuL, HcL, Harm⟩
  all_goals (ihave Hst := cliWire_write_acc Svc Pc cs.cn fs κ ent γ W upL cwL up o last L
               $$ [Hhd HF' HuL HcL Hup Hcw Harm]
             · iframe
               iframe Hhd HF')
  all_goals (imod Hst with ⟨Hup, Hcw, #Hacc, Hre⟩)
  all_goals (try wp_auto)
  all_goals
    wp_apply wp_Write cs.c cs.cn false cs.a cs.la cs.ra _ (cliWriteBytes (Option.map Prod.fst o) last)
        (DFrac.own 1) (interface.mkOk (go.GoType.PointerType internal.poll.DeadlineExceededError.ty) #edl)
        (writeP (Gg := hG.goose_globalGS) cs.cn false Pc W)
        $$ [HB Hsend] as %nw %werr ⟨%wr, %res, Htok, HB, %Hwr, #HE⟩
    · iframe HB
      iframe #
      iapply writeP_init $$ Hsend
    icases _root_.Perennial.net.resErr_netErr _ _ _ _ _ _ _ $$ HE with %Hne
    obtain ⟨-, -, hnone, -⟩ := Hwr
  all_goals cases res
  all_goals (first
    | (have hw := Hne.1 rfl
       subst hw
       (try wp_auto)
       ihave Hinv := Hre $$ %wr %none Htok %hnone
       wp_apply wp_Unlock $$ [$Hwmu $Hwlk Hinv]
       · inext
         iapply (and_elim_l (PROP := IProp GF)) $$ Hinv
         ipureintro; rfl
       (try wp_auto)
       iapply HΦ
       iframe Hop Hdata
       rw [ho, hl]
       (first
         | (isplitl [Hh]
            · iexact Hh)
         | (isplitr
            · itrivial))
       iright
       iframe Hup Hcw)
    | (obtain ⟨pe, rfl⟩ := Hne.2 (by simp)
       (try wp_auto)
       wp_apply (wp_Close cs.c cs.cn false cs.a cs.la cs.ra
           (fun _ => endClosedLb (Gg := hG.goose_globalGS) cs.cn false)) $$ [] as %cerr ⟨%cres, #Hcl, -⟩
       · iframe Hca
         imod close_closed_au (Gg := hG.goose_globalGS) cs.cn false $$ Hcis with ⟨%st0, %d, Hend, Hdir, Hk⟩
         imodintro
         iexists st0, d
         iframe Hend Hdir
         iintro %cres %st' %d' %hco Hend Hdir
         imod Hk $$ %cres %st' %d' %hco Hend Hdir with ⟨-, Hc⟩
         imodintro
         iexact Hc
       (try wp_auto)
       ihave Hinv := Hre $$ %wr %(some _) Htok %hnone
       wp_apply wp_Unlock $$ [$Hwmu $Hwlk Hinv]
       · inext
         iapply (and_elim_r (PROP := IProp GF)) $$ Hinv
         iexact Hcl
       (try wp_auto)
       ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
       · iPkgInit
       ihave #Hes := _root_.Perennial.net.resErr_errStr _ _ _ _ _ _ _ $$ HE
       unfold _root_.Perennial.net.errStr
       icases Hes with ⟨%ii, %hii, #Hem⟩
       ihave #Hm := Hem $$ Hsys
       simp only [interface.mkOk] at hii
       cases hii
       ihave Harg := fmt.isArg_error _ hopF hopE $$ Hm
       wp_apply wp_slice_literal (V := GoInterface) [_]
       isplitr
       · ipureintro; rfl
       iintro %sl ⟨Hsl, -⟩
       (try wp_auto)
       wp_apply (wp_Sprintf go!"transport: %v"
           [.lit go!"transport: ", .dir none _root_.Perennial.fmt.verb_v] _ [_]
           [.method fun _ => True] _ (by fmt_encode) (by fmt_fits)) $$ [$Hsl Harg] as %msg -
       · iapply BigSepL2.bigSepL2_cons.2
         isplitl
         · iexact Harg
         · iapply BigSepL2.bigSepL2_nil.2; itrivial
       (try wp_auto)
       wp_apply wp_transportFailure msg as %st ⟨%c, #Hst, %hc⟩
       have hc0 : c ≠ W32 0 := fun h => hc (by subst h; rfl)
       (try wp_auto)
       wp_apply status.Status.Err.wp_proofRo st c msg hc0 $$ Hst as %e ⟨%ei, %he, #Hg⟩
       subst he
       (try wp_auto)
       ihave #Hmd := cliMdOk_nil (GF := GF)
       wp_apply wp_closeStream s cs Svc Pc fs κ ent γ E I (GoInterface.ok ei) false st map.nil ∅ $$ [HUf]
       · iframe #
         isplitr
         · ileft; ipureintro; rfl
         iintro %σ' %hσ HE -
         rw [GMap.map_size_empty]
         simp only [Nat.lt_irrefl, ↓reduceIte]
         imod HUf $$ %σ' %st %c %msg %ei %hσ %hc Hg HE with ⟨HE, HI⟩
         imodintro
         iframe HE
         iright; iexact HI
       (try wp_auto)
       iapply HΦ
       iframe Hop Hdata
       rw [ho, hl]
       (first
         | (isplitl [Hh]
            · iexact Hh)
         | (isplitr
            · itrivial))
       iright
       iframe Hup Hcw))

end proof

end EtcdGrove
end Perennial
