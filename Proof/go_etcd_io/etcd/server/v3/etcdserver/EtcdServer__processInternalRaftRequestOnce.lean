/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__processInternalRaftRequestOnce.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.AbstractBullets
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PublishFloor
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__processInternalRaftRequestOnce
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getAppliedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__getCommittedIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__FeatureEnabled
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.exceedsRequestLimit
public import Spec.go_etcd_io.etcd.pkg.v3.idutil.Generator__Next
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__AuthInfoFromCtx
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.getRequestType
public import Spec.google_golang_org.protobuf.proto.MarshalIRR
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Spec.go_opentelemetry_io.otel.trace.SpanFromContext
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__parseProposeCtxErr
public import Spec.context.ErrDone
public import Spec.strconv.FormatBool
public import Perennial.Spec.time.Duration__Seconds
public import Spec.github_com.prometheus.client_golang.prometheus.HistogramVec__WithLabelValues
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposerLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.DispatchLemmas
public import GeneratedProof.go_etcd_io.raft.v3

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -9% of this module's CPU (2026-12-22; notes/STATUS.md, "Build performance (2026-12-22)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 1.1s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `getRequestType`'s names are valid UTF-8 (`requestDurationSec`'s label; D19l (iii)). -/
theorem reqTypeName_utf8 (rq : apply.IRRModel) : utf8Valid (reqTypeName rq) := by
  have hite : ∀ {c : Prop} [Decidable c] {a b : GoString}, utf8Valid a → utf8Valid b →
      utf8Valid (if c then a else b) := by
    intro c _ a b ha hb; by_cases h : c
    · rw [if_pos h]; exact ha
    · rw [if_neg h]; exact hb
  unfold reqTypeName; repeat' (first | decide | apply hite)

/-- **The stamped header fits the room `raftRequest`'s callers leave** (`irrHdrRoom`): its user name is at most `2 ^ 19`
bytes (`AuthInfoFromCtx.spec`), its two numbers at most 11 bytes each. -/
theorem hdrSizeOk_user (id rev : w64) {user : GoString} (h : user.length ≤ 2 ^ 19) :
    EtcdPb.hdrSizeOk ⟨id, user, rev, []⟩ := by
  have h1 : varintSize (uint.nat id) ≤ 9 + 1 :=
    varintSize_le_of_lt128 9 _ (Nat.lt_of_lt_of_le (BitVec.isLt id) (by decide))
  have h2 : varintSize (uint.nat rev) ≤ 9 + 1 :=
    varintSize_le_of_lt128 9 _ (Nat.lt_of_lt_of_le (BitVec.isLt rev) (by decide))
  have h3 := EtcdPb.varintSize_le_nine (n := user.length) (by omega)
  unfold EtcdPb.hdrSizeOk EtcdPb.irrHdrRoom EtcdPb.reqHeaderSize EtcdPb.varSize EtcdPb.lenSize
  dsimp only [List.length_nil]
  split <;> split <;> split <;> omega

set_option hygiene false in
/-- The deferred metrics closure (`requestDurationSec.WithLabelValues(reqType,
strconv.FormatBool(success)).Observe(time.Since(start).Seconds())`). -/
local macro "run_metrics" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (time.wp_Since _) $$ [Hmclk] as %_ -
  all_goals try iexact Hmclk
  (try wp_auto)
  wp_apply hSec as %_ -
  (try wp_auto)
  wp_apply hFB as %fb %Hfb
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  (try wp_auto)
  wp_apply Hhl _ _ _ $$ [Hlsl] as %_ ⟨%oi, %Hoi, #Hobs, -⟩
  · iframe #; iframe Hlsl; ipureintro
    refine (prometheus.labelValuesOk_two _ _ _ _ (by first | decide | exact reqTypeName_utf8 _) ?_)
    rw [Hfb]; split <;> decide
  subst Hoi
  iunfold prometheus.observerSpec at Hobs
  (try wp_auto)
  wp_apply Hobs
  (try wp_auto)))

set_option hygiene false in
/-- A return before the proposal: no result, the error (not nil), nothing deposited. -/
local macro "exit_nodep" : tactic => `(tactic| (
  iapply HΦ
  iframe Hrd Hard
  iright
  isplitr
  · ipureintro; exact ⟨rfl, by simp⟩
  isplitr
  · first | iexact HaE | iexact HaTMR | iexact HaRTL
  isplitr
  · first | iexact HpE | iexact HpTMR | iexact HpRTL
  isplitr
  · iexact HpF
  isplitr
  · iunfold srvMaybeDeposited
    iexists false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  isplitr
  · iexact HnA
  ileft; iexact HpR))

set_option hygiene false in
/-- A return after the proposal: no result, the error (not nil), the proposal deposited. -/
local macro "exit_dep" : tactic => `(tactic| (
  iapply HΦ
  iframe Hrd Hard
  iright
  isplitr
  · ipureintro; exact ⟨rfl, by first | assumption | simp⟩
  isplitr
  · first | iexact HaE | iexact HaStop
  isplitr
  · first | iexact HpE | iexact HpStop
  isplitr
  · iexact HpF
  isplitl
  · iunfold srvMaybeDeposited
    iexists true
    simp only [↓reduceIte]
    iexists bs, ⟨id, hv.Username', hv.AuthRevision'⟩, rq'
    iframe Hdep
    ipureintro; exact ⟨Hdec, Hwire⟩
  isplitr
  · iexact HnA
  ileft; iexact HpR))

set_option hygiene false in
/-- `exit_dep` at the joined `select` (its postcondition, before the deferred calls). -/
local macro "exit_dep_q" : tactic => `(tactic| (
  iexists _, _
  isplitr
  · ipureintro; rfl
  iframe «$res0» «$res1» start Hrd Hard
  iright
  isplitr
  · ipureintro; exact ⟨rfl, by first | assumption | simp⟩
  isplitr
  · first | iexact HaE | iexact HaStop
  isplitr
  · first | iexact HpE | iexact HpStop
  isplitr
  · iexact HpF
  isplitl
  · iunfold srvMaybeDeposited
    iexists true
    simp only [↓reduceIte]
    iexists bs, ⟨id, hv.Username', hv.AuthRevision'⟩, rq'
    iframe Hdep
    ipureintro; exact ⟨Hdec, Hwire⟩
  isplitr
  · iexact HnA
  ileft; iexact HpR))

set_option hygiene false in
/-- The rest of the function from `getRequestType(r)` on (after the header is set, `Hhv : «$r0_ptr» ↦ hv`, `Hhvid : hv.ID' = id`). -/
local macro "piro_tail" : tactic => `(tactic| (
  -- the header frozen, the request whole again
  imod reqHeader_freeze_lit ⊤ _ hv id Hhvid Hhvu $$ Hhv with #Hhro
  ihave Hirr : irrReqFull p (apply.withHeader rq ⟨id, hv.Username', hv.AuthRevision'⟩) $$ [Hcl Hla Hhdr]
  · ihave Hx := Hcl $$ %_ %(⟨id, hv.Username', hv.AuthRevision', []⟩ : EtcdPb.ReqHeaderC) %(hdrSizeOk_user id hv.AuthRevision' Hhvn)
        Hla Hhdr Hhro
    iExactEq Hx; rfl
  wp_apply hRT p (apply.withHeader rq ⟨id, hv.Username', hv.AuthRevision'⟩) $$ [Hirr] as Hirr
  · iframe #; iexact Hirr
  rw [show reqTypeName (apply.withHeader rq ⟨id, hv.Username', hv.AuthRevision'⟩) = reqTypeName rq from rfl]
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [Hmclk] as %start -
  all_goals try iexact Hmclk
  (try wp_auto)
  -- frozen for `proto.Marshal`
  imod irrReqFull_freeze ⊤ p _ $$ Hirr with ⟨%cq, %Hcq, #Hro⟩
  obtain ⟨Hcq, Hcqs⟩ := Hcq
  have Hcq0 : cq.id = W64 0 := (congrArg apply.IRRModel.id Hcq.2).trans Hid0
  ihave ⟨#HID, %qh, #Hhdrq, #HIDq⟩ := irrRoC_ids p cq id
    (by rw [Hcq.2]; unfold apply.irrId; simp [apply.withHeader, Hid0]) Hcq0 $$ Hro
  wp_apply hM p cq (apply.withHeader rq ⟨id, hv.Username', hv.AuthRevision'⟩) Hcq.1 Hcq.2 (by simpa using Hdpt) Hcqs $$ []
    as %dsl %merr Hmres
  · iframe #
  (try wp_auto)
  icases Hmres with (⟨%Hmerr, %bs, Hbs, Hbscap, %Hbsdec⟩ | ⟨%Hmerr, #HaE, #HmNc, %HmIs, #HmMsg⟩)
  · subst Hmerr
    (try wp_auto)
    ihave %Hbslen := ownSlice_len _ _ _ $$ Hbs
    wp_if_destruct
    · ihave #HpR := propFailRestIs_rtl _ $$ HeRTL
      ihave #HpF := propFailIs_of_rest E.authMode _ $$ HpR
      ihave #HnA := authNA_errVar rq go_etcd_io.etcd.server.v3.etcdserver.errors.ErrRequestTooLarge (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) eRTL $$ Pauth Perr HeRTL
      run_metrics
      exit_nodep
    obtain ⟨Hdec, Hbsne, Hkeys⟩ := Hbsdec
    generalize HwireR : apply.withHeader rq ⟨id, hv.Username', hv.AuthRevision'⟩ = rq' at Hdec Hkeys
    have Hwire : rq' = apply.withHeader rq ⟨id, hv.Username', hv.AuthRevision'⟩ := HwireR.symm
    have Hk : reqDataOk bs rq' := by
      refine ⟨?_, Hkeys.mono ?_⟩
      · unfold v3rpc.etcdMaxRequestBytesOk v3rpc.etcdMaxRecvMsgSize v3rpc.grpcOverheadBytes at Hmrbv
        word
      unfold v3rpc.etcdMaxRequestBytesOk v3rpc.etcdMaxRecvMsgSize v3rpc.grpcOverheadBytes at Hmrbv
      unfold etcdKeyMax
      word
    have Hidrq : apply.irrId rq' = some id := by
      rw [Hwire]
      unfold apply.irrId
      simp [apply.withHeader, Hid0]
    iunfold idFresh at Hfresh
    icases Hfresh with ⟨Hunc, Hslot, %Hpfx⟩
    imod srv_claim_mint ρ E v.gen id bs rq' F Hdec Hidrq Hpfx $$ HidGen Hmint Hunc HF
      with ⟨%γf, #Hclaim, #Hfl, Hpf⟩
    iunfold waitInvM at Hwi
    icases Hwi with ⟨⟨%RD, #Hwait⟩, #Hwn⟩
    iunfold isWait at Hwait
    icases Hwait with ⟨%wi, %Hwi', #HReg, #HTrig, -⟩
    rw [Hwi']
    (try wp_auto)
    wp_apply HReg $$ %id %(resultΨM E ρ rq' F) [Hslot] as %ch ⟨%γh, Hrecv, #Hregd⟩
    · iframe Hslot
      imodintro
      iunfold reqWaitRM
      iexists bs, rq', γf, F
      iframe Hclaim Hfl
      ipureintro; exact ⟨Hdec, rfl, Hpfx⟩
    (try wp_auto)
    wp_apply hTO (structFieldRef EtcdServer go!"Cfg" s) v.electionTicks v.tickMs $$ [] as %tmo -
    · iframe #
    (try wp_auto)
    wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, -⟩
    · iframe #
    (try wp_auto)
    wp_apply hSp ctx cd $$ [] as %sp #Hsp
    · iframe #
    (try wp_auto)
    ihave #HspR := trace.isSpan_raw (GF := GF) _ $$ Hsp
    iunfold trace.isSpanRaw at HspR
    icases HspR with ⟨%si, %Hsi, #HEnd, #HAddEv, #HRecErr, -⟩
    subst Hsi
    (try wp_auto)
    wp_apply HAddEv
    (try wp_auto)
    imod ownSlice_persist dsl _ _ $$ Hbs with #Hbs
    iunfold srvRaftNode at Hrn
    icases Hrn with ⟨%nd, #Hnd, #Hprop⟩
    iunfold raftPropose at Hprop
    icases Hprop with ⟨%ni, %Hni, #HrLog, #HWits, #HPropose⟩
    -- (linkv-txn stage B1) the id registered in this member's registry, before the proposal
    ihave #Hireg : iprop(idRegdAt ρ.ids ρ.ids.key id) $$ []
    · iunfold idRegdAt
      iexists ρ.wait, γh.takenName
      iframe Hwn Hregd
    -- (step 5) with auth on, the stamped header's binding, which the write's grant carries
    ihave #Hgb : □ (⌜on = true⌝ → stampedHeaderBound s E tok
        ⟨id, hv.Username', hv.AuthRevision'⟩) $$ []
    · iintro !> %hon; subst hon; iexact Hhb
    ihave Hok : reqPropOkFor floor on ρ.raft ρ.kv (stampedHeaderBound s E tok) rq Qh $$ [Hok]
    · icases Hok with ⟨-, Hok⟩; iexact Hok
    imod kv_prop_au_for floor on ρ.raft ρ.kv bs (stampedHeaderBound s E tok) rq rq'
      ⟨id, hv.Username', hv.AuthRevision'⟩ Qh
      (Hbsne (by simp [apply.withHeader])) Hdec Hwire Hk id γf Hidrq HauOn
      $$ Hclog Hkci HrLog Hclaim Hireg Hgb Hok with ⟨Hau, #Hqi⟩
    -- (2026-10-27) a later credit for the node API's `Propose` (its registry's invariant)
    wp_auto_lc 1
    irename Hlc1 => HlcP
    (try wp_auto)
    rw [Hni]
    (try wp_auto)
    wp_apply HPropose $$ %cctx %_ %dsl %bs %(Qh ⟨id, hv.Username', hv.AuthRevision'⟩) [Hpf Hau HlcP] as %perr Hpres
    · iframe Hbs
      isplitr
      · iunfold mvcc.txnCtx; iright; iexact Hcctx
      isplitr
      · ipureintro; exact Hbsne (by simp [apply.withHeader])
      isplitr
      · -- (raft-entsize §3) the `MaxRequestBytes` check
        ipureintro
        unfold v3rpc.etcdMaxRequestBytesOk v3rpc.etcdMaxRecvMsgSize v3rpc.grpcOverheadBytes at Hmrbv
        word
      iframe HlcP
      iunfold srvPropArg
      iframe Hpf Hau Hqi
    (try wp_auto)
    iunfold srvPropRes at Hpres
    icases Hpres with ⟨⟨#Hdep, #HisP⟩, #HaE, #HpI⟩
    iunfold waitRecv at Hrecv
    icases Hrecv with ⟨#Hho, Hcons⟩
    iunfold go_etcd_io.etcd.server.v3.storage.mvcc.counterSpec at Hpfcs
    icases Hpfcs with ⟨#HInc, -⟩
    cases perr with
    | ok pei =>
      ihave #HpE := propErrIs_node _ $$ HpI
      (try wp_auto)
      wp_apply HInc
      (try wp_auto)
      wp_apply HTrig $$ %_ %_ [Hcons]
      · iright; ileft; iexists γh; iframe Hcons Hregd; ipureintro; rfl
      (try wp_auto)
      wp_apply Hcancel
      ihave #HpR := propFailRestIs_raft _ $$ HpI
      ihave #HpF := propFailIs_of_rest E.authMode _ $$ HpR
      ihave #HnA := authNA_raft rq _ $$ Pauth Praft HpI
      run_metrics
      exit_dep
    | nil =>
      wp_auto_lc 1
      iunfold go_etcd_io.etcd.server.v3.storage.mvcc.gaugeSpec at Hppcs
      icases Hppcs with ⟨#HGInc, #HGDec, -⟩
      wp_apply HGInc
      (try wp_auto)
      -- the `select`, joined (`wp_join`): its three ways out return, and the deferred
      -- `proposalsPending.Dec()`, `cancel()` and metrics after them are verified once
      wp_join (Q := fun v => iprop(∃ (res : Loc) (e : GoInterface),
          ⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ res ∗ «$res1_ptr» ↦ e ∗
          start_ptr ↦ start ∗ srvLeadTimeReader s ∗ E.RD ∗
          ((⌜e = GoInterface.nil⌝ ∗ ∃ hm rq',
              ⌜rq' = apply.withHeader rq hm⌝ ∗ apply.resTrace res ∗
              ∃ L, srvRLogLb ρ.raft L ∗ resPostM on E ρ rq' F res L ∗ pubAfterM on E ρ rq' L ∗
                □ Qh hm L ∗ hdrBoundM on s E tok hm) ∨
            ⌜res = null ∧ e ≠ GoInterface.nil⌝ ∗ applyErrIs e ∗ propErrIs e ∗ propFailIs E.authMode e ∗ srvMaybeDeposited ρ rq ∗
              □ (⌜rq.authenticate ≠ none⌝ -∗ auth.authErrOf .authNotEnabled e -∗ False) ∗
              (propFailRestIs e ∨ P))))
        at (let: "$ch1" := _ in _) with [-HΦ defer reqType err]
      · ihave #Hcctx' := Hcctx
        iNamed Hcctx'
        wp_apply HDone as %chD %γD #HcD
        iunfold srvDoneChan at Hdonec
        icases Hdonec with ⟨%γdn, %Qdn, #Hdn⟩
        (try wp_auto)
        ihave #Hho' := Hho
        iunfold isHandoff at Hho'
        icases Hho' with ⟨#Hchan, -⟩
        wp_apply_core chan.wp_select_blocking
        iapply BigAndL.bigAndL_cons.2
        isplit
        · -- the result
          simp only [chan.blockingClausePre]
          iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, ch,
            γh.chanName
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hchan
          iapply handoff_rcv_au γh ch (waitVal γh (resultΨM E ρ rq' F)) iprop(True) iprop(False) false _
            $$ Hho Hlc1 Hcons
          inext
          iintro %x %ok ⟨Hcons', Hgot⟩
          unfold handoffGot
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ok
          · simp only [Bool.false_eq_true, ↓reduceIte]
            icases Hgot with ⟨-, Hf⟩
            iexfalso; iexact Hf
          simp only [↓reduceIte]
          icases Hgot with ⟨Hw, -⟩
          iunfold waitVal at Hw
          icases Hw with (Hres | ⟨-, Hc2⟩)
          rotate_left
          · iunfold handoffConsumer at Hcons' Hc2
            ihave %Hbad := dghostVar_agree _ _ _ _ _ $$ Hcons' Hc2
            cases Hbad
          cases on
          · -- (no-mode N3 m5a) at the auth setting `false`: the one result `resultΨOn`, the model's log `kvModel`
            rw [resultΨM_true]
            iunfold resultΨOn at Hres
            icases Hres with ⟨%ar, %lb, %st, %ltw, %alw, %cl, %Hx, HTr, Hri, #HeW⟩
            subst Hx
            wp_auto_lc 3
            iunfold entryWitOn at HeW
            icases HeW with ⟨%Lw, %mw, %ew, %idw, %γw, #HLw, #Hclw, %Hew, #HpA, #HleasePub, #HkvPub⟩
            obtain ⟨hlk, het, hdecw, hidw, hlbw, halw, hclw⟩ := Hew
            have hidd : idw = id := by rw [Hidrq] at hidw; cases hidw; rfl
            subst hidd
            ihave %Hdd := idClaimAny_agree ρ.ids idw ew.data bs γw γf $$ Hclw Hclaim
            replace Hdd := Hdd.1
            ihave #HWits' := HWits
            iunfold srvPropWits at HWits'
            imod HWits' $$ %bs %(Qh ⟨idw, hv.Username', hv.AuthRevision'⟩) %Lw %mw %ew HisP HLw [] [Hlc1 Hlc2 Hlc3] with #HQr
            · ipureintro; exact ⟨hlk, het, Hdd, Hbsne (by simp [apply.withHeader])⟩
            · iapply (lc_split (n := 2) (m := 1)).2; iframe Hlc3
              iapply (lc_split (n := 1) (m := 1)).2; iframe
            ihave #HLt : iprop(srvRLogLb ρ.raft (Lw.take mw)) $$ []
            · iapply srvRLogLb_mono ρ.raft _ _ (List.take_prefix _ _) $$ HLw
            wp_apply HAddEv
            (try wp_auto)
            iexists _, _
            isplitr
            · ipureintro; rfl
            iframe «$res0» «$res1» start Hrd Hard
            ileft
            isplitr
            · ipureintro; rfl
            iexists ⟨idw, hv.Username', hv.AuthRevision'⟩, rq'
            iframe HTr
            isplitr
            · ipureintro; exact Hwire
            iexists Lw.take mw
            iframe HLt HQr Hhb
            isplitl [Hri]
            rotate_left
            · -- The committed entry is also needed by lease clients with auth off.
              have htk : Lw.take mw ++ [ew] = Lw.take (mw + 1) := by
                rw [List.take_succ, hlk]; rfl
              unfold pubAfterM
              iexists ew
              isplitr
              · rw [htk]; iapply srvRLogLb_mono ρ.raft _ _ (List.take_prefix _ _) $$ HLw
              isplitr
              · ipureintro; exact ⟨het, by rw [Hdd]; exact Hbsne (by simp [apply.withHeader]), hdecw⟩
              rw [htk]; iframe HleasePub; iexact HkvPub
            iunfold resultIsWOn at Hri
            icases Hri with ⟨%Hnn, %y, %y', %out, %Hst, %Hao, Hr1, Hr2, Hr3, Hr4, Hr5, #Hr6, #HrP, #HqA, Hr7, #Hr8, %Hr9, Hg, Hv⟩
            iunfold resPostM
            isplitr
            · ipureintro; exact Hnn
            iexists y, y', out
            have heqT : (kvLeases ρ.kv (Lw.take mw)).ids = ltw.ids := by
              unfold kvLeases; rw [hlbw]
            rw [heqT, halw]
            iframe Hr1 Hr2 Hr3 Hr4 Hr5 Hg Hv
            isplitr
            · ipureintro
              refine ⟨by rw [hclw]; exact Hst.1, Hst.2.1, Hst.2.2.2.1, st, ltw, ?_, by rw [Hst.2.2.1]; exact Hst.2.2.2.2.1,
                fun hc => Hst.2.2.2.2.2 (by rw [← halw]; exact hc.1) hc.2⟩
              rw [Hst.2.2.1]; exact hlbw
            isplitr
            · ipureintro; exact Hao
            simp only [adminTieM, authnArM]
            isplitr
            · itrivial
            isplitr
            · unfold kvAuth; rw [hlbw]; iexact HrP
            isplitr
            · unfold kvAuth; rw [hlbw]; iexact HqA
            iframe Hr8
            isplitr
            · itrivial
            ipureintro; first | exact Hr9 | exact Hr9.2
          · -- the mode on: `resultΨOn`, the mode-`on` model and the auth layer's verdict
            rw [resultΨM_true]
            iunfold resultΨOn at Hres
            icases Hres with ⟨%ar, %lb, %st, %ltw, %alw, %cl, %Hx, HTr, Hri, #HeW⟩
            subst Hx
            wp_auto_lc 3
            iunfold entryWitOn at HeW
            icases HeW with ⟨%Lw, %mw, %ew, %idw, %γw, #HLw, #Hclw, %Hew, #HpA, #HleasePub, #HkvPub⟩
            obtain ⟨hlk, het, hdecw, hidw, hlbw, halw, hclw⟩ := Hew
            have hidd : idw = id := by rw [Hidrq] at hidw; cases hidw; rfl
            subst hidd
            ihave %Hdd := idClaimAny_agree ρ.ids idw ew.data bs γw γf $$ Hclw Hclaim
            replace Hdd := Hdd.1
            ihave #HWits' := HWits
            iunfold srvPropWits at HWits'
            imod HWits' $$ %bs %(Qh ⟨idw, hv.Username', hv.AuthRevision'⟩) %Lw %mw %ew HisP HLw [] [Hlc1 Hlc2 Hlc3] with #HQr
            · ipureintro; exact ⟨hlk, het, Hdd, Hbsne (by simp [apply.withHeader])⟩
            · iapply (lc_split (n := 2) (m := 1)).2; iframe Hlc3
              iapply (lc_split (n := 1) (m := 1)).2; iframe
            ihave #HLt : iprop(srvRLogLb ρ.raft (Lw.take mw)) $$ []
            · iapply srvRLogLb_mono ρ.raft _ _ (List.take_prefix _ _) $$ HLw
            wp_apply HAddEv
            (try wp_auto)
            iexists _, _
            isplitr
            · ipureintro; rfl
            iframe «$res0» «$res1» start Hrd Hard
            ileft
            isplitr
            · ipureintro; rfl
            iexists ⟨idw, hv.Username', hv.AuthRevision'⟩, rq'
            iframe HTr
            isplitr
            · ipureintro; exact Hwire
            iexists Lw.take mw
            iframe HLt HQr Hhb
            isplitl [Hri]
            rotate_left
            · -- (E3t) the auth state after the entry, published
              have htk : Lw.take mw ++ [ew] = Lw.take (mw + 1) := by
                rw [List.take_succ, hlk]; rfl
              unfold pubAfterM
              iexists ew
              isplitr
              · rw [htk]; iapply srvRLogLb_mono ρ.raft _ _ (List.take_prefix _ _) $$ HLw
              isplitr
              · ipureintro; exact ⟨het, by rw [Hdd]; exact Hbsne (by simp [apply.withHeader]), hdecw⟩
              rw [htk]; iframe HleasePub HkvPub
              rw [← kvAuth_unmasked]; unfold kvAuth; iexact HpA
            iunfold resultIsWOn at Hri
            icases Hri with ⟨%Hnn, %y, %y', %out, %Hst, %Hao, Hr1, Hr2, Hr3, Hr4, Hr5, #Hr6, #HrP, #HqA, Hr7, #Hr8, %Hr9, Hg, Hv⟩
            iunfold resPostM
            isplitr
            · ipureintro; exact Hnn
            iexists y, y', out
            have heqT : (kvLeases ρ.kv (Lw.take mw)).ids = ltw.ids := by
              unfold kvLeases; rw [hlbw]
            rw [heqT, halw]
            iframe Hr1 Hr2 Hr3 Hr4 Hr5 Hg Hv
            isplitr
            · ipureintro
              refine ⟨by rw [hclw]; exact Hst.1, Hst.2.1, Hst.2.2.2.1, st, ltw, ?_, by rw [Hst.2.2.1]; exact Hst.2.2.2.2.1,
                fun hc => Hst.2.2.2.2.2 (by rw [← halw]; exact hc.1) hc.2⟩
              rw [Hst.2.2.1]; exact hlbw
            isplitr
            · ipureintro; exact Hao
            -- (E3x) the admin result's tie, at the state the entry met
            isplitr
            · simp only [adminTieM, hlbw]
              iexact Hr6
            isplitr
            · unfold kvAuth; rw [hlbw]; iexact HrP
            isplitr
            · unfold kvAuth; rw [hlbw]; iexact HqA
            -- (C1's A3) an `Authenticate`'s response
            iframe Hr7 Hr8
            ipureintro; first | exact Hr9 | exact Hr9.2
        iapply BigAndL.bigAndL_cons.2
        isplit
        · -- the context done: give up
          simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, chD, γD
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply context.isContextDone_is_chan $$ HcD
          iapply context.isContextDone_receive _ _ _ _ $$ HcD
          iintro ⟨#HPD, #HCC⟩
          (try wp_auto)
          wp_apply HInc
          (try wp_auto)
          wp_apply HTrig $$ %_ %_ [Hcons]
          · iright; ileft; iexists γh; iframe Hcons Hregd; ipureintro; rfl
          (try wp_auto)
          wp_apply hED cctx _ $$ [HCC] as %cerr ⟨%Hcerr, #Hcerrv⟩
          · iframe #
          (try wp_auto)
          wp_apply hPE cerr start Hcerr $$ [Hrd] as %perr ⟨Hrd, %Hperr, #HaE, #HpE, #HcP⟩
          · iframe Hrd
            isplitl
            · iapply (isServerReqM_split _ _ _ _).2; iframe HsrvB
              isplit
              · iexists v; iexact Hv
              ipureintro; exact HauOnM
            iexact Hcerrv
          (try wp_auto)
          ihave #HpR := propFailRestIs_ctx _ $$ HcP
          ihave #HpF := propFailIs_of_rest E.authMode _ $$ HpR
          ihave #HnA := authNA_ctxProp rq _ $$ Pauth Perr HcP
          exit_dep_q
        iapply BigAndL.bigAndL_cons.2
        isplit
        · -- the server stopped
          simp only [chan.blockingClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, v.done, γdn
          isplitr
          · ipureintro; rfl
          isplitr
          · iapply ownBroadcastChan_is_chan $$ Hdn
          iapply broadcast_chan_receive _ _ _ _ _ $$ Hdn
          iintro ⟨-, -⟩
          (try wp_auto)
          ihave #HpR := propFailRestIs_stop _ $$ HeStop
          ihave #HpF := propFailIs_of_rest E.authMode _ $$ HpR
          ihave #HnA := authNA_errVar rq go_etcd_io.etcd.server.v3.etcdserver.errors.ErrStopped (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) eStop $$ Pauth Perr HeStop
          exit_dep_q
        iapply BigAndL.bigAndL_nil.2
        itrivial
      iintro ⟨%res, %e, %Hv, «$res0», «$res1», start, Hrd, Hard, Hpost⟩
      subst Hv
      (try wp_auto)
      wp_apply HGDec
      (try wp_auto)
      wp_apply Hcancel
      run_metrics
      iapply HΦ
      iframe Hrd Hard Hpost
  · ihave #HpE := propErrIs_marshal _ HmIs $$ HmNc HmMsg
    rcases merr with mei | _
    · ihave #HpR := propFailRestIs_marshal _ HmIs $$ []
      · iframe #
      ihave #HpF := propFailIs_of_rest E.authMode _ $$ HpR
      ihave #HnA := authNA_marshal rq _ HmIs $$ Pauth
      run_metrics
      exit_nodep
    · exact absurd rfl Hmerr.1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Retain the requested-log bound when the caller supplies the publishing permission. -/
theorem EtcdServer.processInternalRaftRequestOnce.wp_proofFloor (floor : Bool)
    (hAI : EtcdServer.getAppliedIndex.spec (GF := GF) (hG := hG))
    (hCI : EtcdServer.getCommittedIndex.spec (GF := GF) (hG := hG))
    (hFE : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (hEx : exceedsRequestLimit.spec (GF := GF) (hG := hG))
    (hNext : idutil.Generator.Next.spec (GF := GF) (hG := hG))
    (hAuth : EtcdServer.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (hRT : getRequestType.spec (GF := GF) (hG := hG))
    (hM : proto.MarshalIRR.spec (GF := GF) (hG := hG))
    (hTO : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hSp : trace.SpanFromContext.spec (GF := GF) (hG := hG))
    (hPE : EtcdServer.parseProposeCtxErr.spec (GF := GF) (hG := hG))
    (hED : context.ErrDone.spec (GF := GF) (hG := hG))
    (hFB : strconv.FormatBool.spec (GF := GF) (hG := hG))
    (hSec : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hWL : prometheus.HistogramVec.WithLabelValues.spec (GF := GF) (hG := hG)) :
    EtcdServer.processInternalRaftRequestOnce.specFloor (GF := GF) (hG := hG) floor := by
  intro s E ρ ctx cd tok p rq Qh P F Hid0 Hdpt
  -- the proof is over the mode as a variable `on` (it cases on it at the handoff's receipt)
  have hPE := hPE s E ρ
  generalize ρ.kv.au = on at hPE ⊢
  wp_start as ⟨#Hsrv, Hrd, Hard, Hcred, #Hctx, #Hlib, #Htok, #Hspc, Hirr, Hok, #HF⟩
  imod machineClockLb_min with #Hmclk
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave ⟨⟨%v, #Hv⟩, #HsrvB, %HauOnM⟩ := (isServerReqM_split _ _ _ _).1 $$ Hsrv
  have HauOn := HauOnM.1
  ihave #Hv' := Hv
  iunfold srvReqFieldsAtM at Hv'
  icases Hv' with ⟨#Hgen, #HidGen, #Hw, #Hwi, #Hrn, #Hmrb, #Hfgf, #Hfg, #Hcca, #Het, #Htm,
    #Has, #Hras, #Hdone, #Hdonec, #Hmid, #Hlead, #Hcl, #Htr, #Hpeers, #Hidx, #Hmint, #Hclog, #Hkci,
    %HcfgnnP⟩
  obtain ⟨Hcfgnn, Hmrbv⟩ := HcfgnnP
  ihave #Pidutil : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.idutil $$ []
  · iPkgInit
  ihave #Pproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Ptrace : isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.trace $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pstrconv : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Pprom : isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  ihave #Pauth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave #Praft : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  iunfold srvIndexInvsM at Hidx
  icases Hidx with ⟨%γr, #Hai, #Hci⟩
  wp_apply hAI on s E γr $$ [] as %ai -
  · iframe #
  (try wp_auto)
  wp_apply hCI s γr none $$ [] as %ci -
  · iframe #; iunfold srvCommittedOwnOpt; itrivial
  (try wp_auto)
  wp_apply hFE s v.fg _ none $$ [] as %en -
  · iframe #; ipureintro; simp [serverFeatures]
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨⟨%hist, #Hhist, %Hhl⟩, ⟨%pfc, #Hpfc, #Hpfcs⟩, ⟨%ppc, #Hppc, #Hppcs⟩, -,
    ⟨#HTMR, #HRTL, #HStop, -⟩⟩, -⟩
  ihave ⟨%eTMR, #HeTMR, #HaTMR⟩ := errVarLeaf_get _ $$ HTMR
  ihave ⟨%eRTL, #HeRTL, #HaRTL⟩ := errVarLeaf_get _ $$ HRTL
  ihave ⟨%eStop, #HeStop, #HaStop⟩ := errVarLeaf_get _ $$ HStop
  ihave #HpTMR := propErrIs_var _ (by simp [propErrVars]) _ $$ HeTMR
  ihave #HpRTL := propErrIs_var _ (by simp [propErrVars]) _ $$ HeRTL
  ihave #HpStop := propErrIs_var _ (by simp [propErrVars]) _ $$ HeStop
  wp_apply hEx ai ci p rq en $$ [Hirr] as Hirr
  · iframe # Hirr
  cases hx : exceedsLimit ai ci rq.leaseRevoke.isSome en
  · (try wp_auto)
    wp_apply hNext ρ.ids v.gen (srvFloorFact E) $$ [Hcred] as %id ⟨Hfresh, %pfx, %s0, %j, #Hpfx, %Hidshape⟩
    · iframe #; iframe Hcred
    (try wp_auto)
    ihave ⟨%la, %h0, Hla, %Hlan, Hhdr, Hcl⟩ := irrReqOwn_header p rq $$ Hirr
    (try wp_auto)
    -- `if r.Authenticate == nil { authInfo, err := s.AuthInfoFromCtx(ctx); if err != nil { return
    -- nil, err }; .. }`, joined (`wp_join`): falling through with the header set (`Hhv`), or
    -- returning the error; the rest (`piro_tail`) is verified once, not once per way (the
    -- receiver and the context, read-only from here on, for both)
    ipersist s
    ipersist ctx
    wp_join (Q := fun v => iprop(
        (⌜v = executeVal⌝ ∗ ∃ hv : etcdserverpb.RequestHeader, «$r0_ptr» ↦ hv ∗ ⌜hv.ID' = id ∧ hv.unknownFields' = slice.nil ∧ hv.Username'.length ≤ 2 ^ 19⌝ ∗
          structFieldRef etcdserverpb.InternalRaftRequest go!"Authenticate" p ↦ la ∗
          structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ «$r0_ptr» ∗ r_ptr ↦ p ∗
          E.RD ∗ hdrBoundM on s E tok ⟨id, hv.Username', hv.AuthRevision'⟩ ∗
          «$res0_ptr» ↦ Loc.null ∗ «$res1_ptr» ↦ GoInterface.nil ∗ (P ∧ reqPropOkFor floor on ρ.raft ρ.kv (stampedHeaderBound s E tok) rq Qh)) ∨
        (∃ aei : GoInterfaceOk, ⌜v = returnVal #()⌝ ∗ E.RD ∗
          applyErrIs (GoInterface.ok aei) ∗ propErrIs (GoInterface.ok aei) ∗ propFailIs E.authMode (GoInterface.ok aei) ∗ authNA rq (GoInterface.ok aei) ∗
          «$res0_ptr» ↦ Loc.null ∗
          «$res1_ptr» ↦ (GoInterface.ok aei : GoInterface) ∗ P)))
      at next with [«$r0» Hla Hhdr r Hard «$res0» «$res1» Hok]
    · cases hau : rq.authenticate with
      | some am =>
        have hla : la ≠ null := fun h => by rw [Hlan.1 h] at hau; cases hau
        (try wp_auto)
        rw [decide_eq_false hla]
        (try wp_auto)
        ileft
        isplitr
        · ipureintro; rfl
        iexists _; iframe «$r0» Hla Hhdr r Hard «$res0» «$res1» Hok
        isplitr
        · ipureintro; exact ⟨rfl, rfl, by simp⟩
        iapply hdrBoundM_empty _ _ _ _ _ rfl rfl
      | none =>
        have hla : la = null := Hlan.2 hau
        (try wp_auto)
        wp_if_destruct
        · wp_apply EtcdServer.AuthInfoFromCtx.wpM on hAuth s E v.auth v.cca ctx cd tok $$ [Hard]
            as %au %aerr ⟨Hard, Hau, #HaE0, #Hab, #HaWhy⟩
          · iframe Hard; iframe #
            iunfold mvcc.txnCtx; iright; iexact Hctx
          ihave #HaE := authApplyErrIs_apply _ $$ HaE0
          ihave #HpE := propErrIs_auth _ $$ HaE0
          (try wp_auto)
          cases aerr with
          | ok aei =>
            (try wp_auto)
            iright
            iexists aei
            isplitr
            · ipureintro; rfl
            ihave Hok : P $$ [Hok]
            · icases Hok with ⟨Hok, -⟩; iexact Hok
            iframe Hard HaE HpE «$res0» «$res1» Hok
            isplitr
            · -- (hServe G2) the store's error with why: the flag read `true`
              have hne : (GoInterface.ok aei : GoInterface) ≠ GoInterface.nil := by intro h; cases h
              ihave ⟨#Hinv, #Hon⟩ := HaWhy $$ %hne
              ihave #HaV : authErrVarIs (GoInterface.ok aei) $$ []
              · iunfold authApplyErrIs at HaE0
                icases HaE0 with ⟨-, #H⟩; iexact H
              iapply propFailIs_auth E.authMode _ $$ [$HaV $Hinv]
              iintro !> -
              iexists 0
              iexact Hon
            iapply (authNA_notAuthn (GF := GF) rq _ hau)
          | nil =>
            (try wp_auto)
            wp_join iprop(∃ hv : etcdserverpb.RequestHeader, «$r0_ptr» ↦ hv ∗ ⌜hv.ID' = id ∧ hv.unknownFields' = slice.nil ∧ hv.Username'.length ≤ 2 ^ 19⌝ ∗
                structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ «$r0_ptr» ∗ r_ptr ↦ p ∗
                hdrBoundM on s E tok ⟨id, hv.Username', hv.AuthRevision'⟩)
              with [«$r0» Hau authInfo Hhdr r] as ⟨%hv, Hhv, %Hhvid, Hhdr, r, #Hhb⟩
            · iexists _; iframe «$r0» Hhdr r
              isplitr
              · ipureintro; exact ⟨rfl, rfl, by simp⟩
              iapply hdrBoundM_empty _ _ _ _ _ rfl rfl
            · iunfold authInfoOpt at Hau
              icases Hau with (%Hn | ⟨%user, %rev, %Hun, #Hai⟩)
              · exfalso; simp_all
              ihave #Hhb := hdrBoundM_of_ctxBound on s E tok _ id user rev $$ [Hab Hai]
              · iframe Hab Hai
              iunfold authInfoIs at Hai
              icases Hai with ⟨-, #HU, #HR⟩
              (try wp_auto)
              wp_join_done
              iexists _; iframe «$r0» Hhdr r Hhb; ipureintro; exact ⟨rfl, rfl, Hun⟩
            ileft
            isplitr
            · ipureintro; rfl
            iexists hv; iframe Hhv Hla Hhdr r Hard Hhb «$res0» «$res1» Hok; ipureintro; exact Hhvid
        · exact absurd hla Hif
    iintro (⟨%Hv, %hv, Hhv, %Hhvid0, Hla, Hhdr, r, Hard, #Hhb, «$res0», «$res1», Hok⟩ |
      ⟨%aei, %Hv, Hard, #HaE, #HpE, #HpF, #HnA, «$res0», «$res1», Hok⟩)
    · subst Hv
      obtain ⟨Hhvid, Hhvu, Hhvn⟩ := Hhvid0
      (try wp_auto)
      piro_tail
    · subst Hv
      (try wp_auto)
      iapply HΦ
      iframe Hrd Hard
      iright
      isplitr
      · ipureintro; exact ⟨rfl, by simp⟩
      isplitr
      · iexact HaE
      isplitr
      · iexact HpE
      isplitr
      · iexact HpF
      isplitr
      · iunfold srvMaybeDeposited
        iexists false
        simp only [Bool.false_eq_true, ↓reduceIte]
        itrivial
      isplitr
      · iexact HnA
      iright; iexact Hok
  · (try wp_auto)
    iapply HΦ
    iframe Hrd Hard
    iright
    isplitr
    · ipureintro; exact ⟨rfl, by simp⟩
    isplitr
    · iexact HaTMR
    isplitr
    · iexact HpTMR
    ihave #HpR := propFailRestIs_tmr _ $$ HeTMR
    isplitr
    · iapply propFailIs_of_rest E.authMode _ $$ HpR
    isplitr
    · iunfold srvMaybeDeposited
      iexists false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    isplitr
    · iapply (authNA_errVar rq go_etcd_io.etcd.server.v3.etcdserver.errors.ErrTooManyRequests (by unfold go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs; simp) eTMR) $$ Pauth Perr HeTMR
    ileft; iexact HpR

theorem EtcdServer.processInternalRaftRequestOnce.wp_proof
    (hAI : EtcdServer.getAppliedIndex.spec (GF := GF) (hG := hG))
    (hCI : EtcdServer.getCommittedIndex.spec (GF := GF) (hG := hG))
    (hFE : EtcdServer.FeatureEnabled.spec (GF := GF) (hG := hG))
    (hEx : exceedsRequestLimit.spec (GF := GF) (hG := hG))
    (hNext : idutil.Generator.Next.spec (GF := GF) (hG := hG))
    (hAuth : EtcdServer.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (hRT : getRequestType.spec (GF := GF) (hG := hG))
    (hM : proto.MarshalIRR.spec (GF := GF) (hG := hG))
    (hTO : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hSp : trace.SpanFromContext.spec (GF := GF) (hG := hG))
    (hPE : EtcdServer.parseProposeCtxErr.spec (GF := GF) (hG := hG))
    (hED : context.ErrDone.spec (GF := GF) (hG := hG))
    (hFB : strconv.FormatBool.spec (GF := GF) (hG := hG))
    (hSec : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hWL : prometheus.HistogramVec.WithLabelValues.spec (GF := GF) (hG := hG)) :
    EtcdServer.processInternalRaftRequestOnce.spec (GF := GF) (hG := hG) := by
  exact EtcdServer.processInternalRaftRequestOnce.wp_proofFloor false hAI hCI hFE hEx hNext hAuth hRT hM hTO hSp hPE hED hFB hSec hWL

end proof

end EtcdGrove
end Perennial
