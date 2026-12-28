/-
The proof of `grpc.clientTransportStream.handleRSTStream`
(`Spec/google_golang_org/grpc/clientTransportStream__handleRSTStream.lean`): for a `REFUSED_STREAM`,
`unprocessed` set under `s.mu` with the caller's update; the code from `http2ErrConvTab`'s slice (grpc's
package fact) or `Unknown`; for `Canceled`, the context's `Deadline()` (`isContext`), `time.Now()` and
`Time.After`; `errCodeString`'s name, `status.Newf`'s status, its `Err()` (`status.Status.Err.wp_proofRo`), then
`closeStream`'s spec at the nil metadata, without a cancel.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__handleRSTStream
public import Spec.google_golang_org.grpc.clientTransportStream__closeStream
public import Spec.google_golang_org.grpc.errCodeString
public import Spec.google_golang_org.grpc.status.Newf
public import Perennial.Spec.time.Time__After
public import Perennial.Spec.time.Now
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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [ist_sem : google_golang_org.grpc.internal.status.Assumptions]

theorem grpcHttp2ErrConvTab_ne_OK :
    ∀ c ∈ _root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrConvTab, c ≠ W32 0 := by
  intro c hc
  simp only [_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrConvTab, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl := hc <;> decide

theorem grpc.clientTransportStream.handleRSTStream.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Now : _root_.Perennial.time.Now.spec (GF := GF) (hG := hG))
    (wp_After : time.Time.After.spec (GF := GF) (hG := hG))
    (wp_errCodeString : grpc.errCodeString.spec (GF := GF) (hG := hG))
    (wp_Newf : status.Newf.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.clientTransportStream.closeStream.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.handleRSTStream.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I ci cd errCode
  wp_start as ⟨#Hs, #Hctx, HUr, HU⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%sl, #Hg, #Hsl⟩, -⟩
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  obtain ⟨Hl1, -⟩ := Hsll
  have hlen : sint.Z sl.len = 14 := by
    rw [_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrConvTab_length] at Hl1
    unfold sint.nat at Hl1
    have e : sint.Z sl.len = BitVec.toInt sl.len := rfl
    omega
  ihave #HsH : (cliStreamH s cs Svc Pc fs κ ent γ E I : IProp GF) $$ []
  · iexact Hs
  iunfold cliStreamH at Hs
  icases Hs with ⟨%γc, %addrs, %ics, %dopts, %Ok, #Hcc, #Hconn, #Hctxf, #Hmeth, #Hmax, #Hrecv,
    #Hhch, #Hdch, #Hca, #Hcis, #Hq, #Hcore, #Hbh, #Hbd, #Hwmu, #Hmu⟩
  iunfold cliStateMu at Hmu
  icases Hmu with ⟨%γHmu, #Hmu⟩
  iunfold cliCtxOk at Hctx
  icases Hctx with ⟨%hci, #Hci⟩
  (try wp_auto)
  by_cases h7 : errCode = W32 7
  all_goals first
    | (rw [decide_eq_true h7]
       (try wp_auto)
       wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
       iunfold cliStateLk at HR
       icases HR with ⟨%σ, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hch, HE⟩
       imod HUr $$ %h7 %σ HE with HE
       ihave Hch : cliChans s cs γ { σ with unp := true } $$ [Hch]
       · unfold cliChans; dsimp only; iexact Hch
       (try wp_auto)
       wp_apply wp_Unlock $$ [$Hmu $Hlk H1 H2 H3 H4 H5 H6 H7 H8 H9 Hch HE]
       · inext; iunfold cliStateLk; iexists { σ with unp := true }; dsimp only; iframe
       (try wp_auto))
    | (rw [decide_eq_false h7]
       iclear HUr
       (try wp_auto))
  -- the code: `http2ErrConvTab[errCode]`, or `Unknown`
  all_goals rw [hlen]
  all_goals by_cases hlt : uint.Z errCode < 14
  all_goals first
    | (guard_hyp hlt : uint.Z errCode < 14
       rw [decide_eq_true (show uint.Z errCode < uint.Z (W32 14) by word)]
       (try wp_auto)
       obtain ⟨c0, hx⟩ : ∃ x,
           _root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrConvTab[uint.nat errCode]? = some x :=
         ⟨_, List.getElem?_eq_getElem (by
           rw [_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcHttp2ErrConvTab_length]; word)⟩
       have hi : sint.Z (W64 (uint.Z errCode)) = uint.Z errCode := by word
       rw [hi, hlen, ite_eq_left_of_eq_true _ _
         (eq_true (by word : 0 ≤ uint.Z errCode ∧ uint.Z errCode < 14))]
       wp_apply (wp_load_slice_index (V := w32) sl (uint.Z errCode) _ DFrac.discard c0 (by word)) $$ [$Hsl] as -
       · ipureintro; simpa [uint.nat] using hx
       have hc0 : c0 ≠ W32 0 := grpcHttp2ErrConvTab_ne_OK c0 (List.mem_of_getElem? hx)
       clear hx
       (try wp_auto))
    | (guard_hyp hlt : ¬uint.Z errCode < 14
       rw [decide_eq_false (show ¬uint.Z errCode < uint.Z (W32 14) by word)]
       have hc0 : W32 2 ≠ W32 0 := by decide
       revert hc0
       generalize W32 2 = c0
       intro hc0
       (try wp_auto))
  -- `Canceled`: `DeadlineExceeded` once the context's deadline has passed
  all_goals by_cases hcan : c0 = W32 1
  all_goals first
    | (guard_hyp hcan : ¬c0 = W32 1
       rw [decide_eq_false hcan]
       (try wp_auto))
    | (guard_hyp hcan : c0 = W32 1
       rw [decide_eq_true hcan]
       (try wp_auto)
       rw [hci]
       ihave #Hdl := _root_.Perennial.context.deadlineSpec_isContext ci cd $$ Hci
       unfold _root_.Perennial.context.deadlineSpec
       wp_apply Hdl $$ [] as %tdl -
       cases hD : cd.Deadline
       all_goals first
         | (guard_hyp hD : cd.Deadline = none
            (try wp_auto))
         | ((try wp_auto)
            wp_apply (wp_Now _) $$ [$Hmclk] as %tn -
            (try wp_auto)
            wp_apply wp_After
            generalize time.Time.after _ _ = b
            cases hb : b
            all_goals first
              | (guard_hyp hb : b = true
                 (try wp_auto))
              | ((try wp_auto)
                 clear hc0 hcan
                 have hc0 : W32 4 ≠ W32 0 := by decide
                 revert hc0
                 generalize W32 4 = c0
                 intro hc0)))
  -- `status.Newf`'s status of the code `c0` (not `OK`), its `Err()`, then `closeStream`
  all_goals
    wp_apply wp_errCodeString as %nm -
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface) [_]
    isplitr
    · ipureintro; rfl
    iintro %sla ⟨Hsla, -⟩
    (try wp_auto)
    wp_apply (wp_Newf c0 go!"stream terminated by RST_STREAM with error code: %v"
        [.lit go!"stream terminated by RST_STREAM with error code: ", .dir none _root_.Perennial.fmt.verb_v]
        _ [_] [.str nm] _ (by fmt_encode) (by fmt_fits)) $$ [$Hsla] as %st ⟨%m, -, -, -, #Hst⟩
    · iapply BigSepL2.bigSepL2_cons.2
      isplitl []
      · unfold _root_.Perennial.fmt.isArg
        ipureintro; exact _root_.Perennial.fmt.StrArg.str nm
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
    (try wp_auto)
    wp_apply status.Status.Err.wp_proofRo st c0 m hc0 $$ Hst as %e ⟨%ei, %he, #Hgs⟩
    subst he
    (try wp_auto)
    ihave #Hmd := cliMdOk_nil (GF := GF)
    wp_apply wp_closeStream s cs Svc Pc fs κ ent γ E I (GoInterface.ok ei) false st map.nil ∅ $$ [HU]
    · iframe #
      isplitr
      · ileft; ipureintro; rfl
      iintro %σ' %hσ HE -
      rw [GMap.map_size_empty]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      have hc0' : (#c0 : val) ≠ google_golang_org.grpc.codes.OK := fun h => hc0 (go.intoVal_inj h)
      imod HU $$ %σ' %st %c0 %m %ei %hσ %hc0' Hgs HE with ⟨HE, HI⟩
      imodintro
      iframe HE
      iright; iexact HI
    (try wp_auto)
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
