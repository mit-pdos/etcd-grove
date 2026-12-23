-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/NodeAdvanceTraced.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart). **`node.Advance`'s one proof** (2026-11-12, trace-check
implementation step 1; the design's §3.1, A5): the traced triple `node.Advance.tracedSpec`
(`TracedAdvanceSpec.lean`), for every cluster, from which `node.Advance.spec` is the instance at `ms = []`
(`node__Advance.lean`). Until then this was `node__Advance.lean`'s body: the raw triple over raft's
internals gains the driver's claim (`rtkClaim`, gated) and, unless the node stopped, the claimed
messages' tokens (`trTokR`), which the escrow's swap at the `advancec` rendezvous gives
(`adv_send_au`, `InvRtk.lean`). An internal module (not a proof file of the layout: it proves a second
triple), linked for clients in `TracedLinked.lean`. -/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__Advance
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedAdvanceSpec
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvAdvance
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeReady
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApplyConf
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvBoot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__ProposeConfChange
public import RaftNoAx.Spec.go_etcd_io.raft.v3.NewRawNode
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApi
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApiView
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApiDec
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule

@[expose] public section

noncomputable section


namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-! ## The raw triple (internal: private to this file)

What the proof over raft's internals shows, from which the wrapper (below) derives the spec. Its documentation, as when it was the spec (until 2026-10-28):
-/

/-! Lean-first (no Rocq counterpart).

## `node.Advance()` (node.go:549)

The driver, done with a `Ready` (its entries appended: the storage's receipt), hands it
back to `run` (`advancec <- struct{}{}`, `advanceP`); its token is idle again, at the
committed log handed out so far. (2026-10-29, stage U9a) Or the node stopped (`n.done` fired):
the driver's token idle at the same log, its view of the configuration unchanged.

(D19i part 1, 2026-10-18) And the storage's floor is at least the committed log handed out
(`storFloor`): `run` raises it at the rendezvous (`advInv`), so the application may compact
and snapshot its storage up to what it applied, before `run`'s `rn.Advance` moves `applied`.

(D22 S-d4, 2026-10-21) For the `Ready`'s snapshot `L` (its loan, `nodeDriverBusy`): after a
`Ready` with a snapshot the receipt is the storage at the snapshot with the half of the snapshot
(`advReceipt`, `snapReceipt`), and no floor is raised (`reqWit γ none`); after one without, the
floor's witness -- unless a snapshot was restored since (at a node that takes snapshots, `snapIn`:
`reqWit`'s second case), which a client in raft's no-snapshot mode, in the dynamic mode or at a
node that takes no `MsgSnap` refutes (`reqWit_none`).
-/

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
private abbrev node.Advance.specRaw : Prop :=
  ∀ (γ : NodeNames) (id : w64) (n : NodeH) (ds es : List EntryM) (ca : Nat)
    (cfg : CCState) (p : HardStateM) (L : Option SnapLoan) (ms : List QMsg),
  -- (2026-12-04, raft boot-pending, session bp7) at a boot-pending view, the committed log handed
  -- out not past the view (`node.Advance.spec`'s boot premise, at raft's names: `bootPendV`)
  (L = none → bootPendV γ.raft ca cfg → ds.length ≤ ca) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      -- (2026-11-12, trace-check implementation step 1) at a traced node, the driver's claim
      gateTr γ.raft.reTrace (rtkClaim γ.esc ms) ∗
      nodeDriverBusy γ id n.loc ds es p L ∗ advReceipt γ.stor ds.length es L ∗ nodeCfg γ ca cfg ∗
      -- (2026-10-15, stage N) **A1**, in the dynamic mode: every conf entry of the committed log
      -- handed out has been applied (`node.ApplyConfChange`): none past the driver's configuration
      -- index (`issues/raft-advance-before-applyconfchange.md`); (2026-10-28, the decision switch) or
      -- skipped, rejected over decisions recorded (`undecFree`); (raft-final, 2026-10-29, the
      -- design's A1) only after a `Ready` without a snapshot; (2026-11-24, option D of
      -- `notes/raft-restart-confpoint.md`) the view's configuration kept up to the committed log
      -- handed out (`cfgKeepIn`)
      □ (⌜L = none⌝ -∗ cfgKeepIn γ.raft γ.mode ds ca ds.length cfg) ∗
      -- (2026-11-01, durability stage I-3/I-8) `run`'s halves of the recorded durable state and of
      -- the batch's maps, with the fragments *enter* minted (`advanceP`)
      (∃ (y : RaftState × StateType) (W : DurMaps), dghostVar γ.dur (DFrac.own (1 : Qp).half) y ∗
        dghostVar γ.bw (DFrac.own (1 : Qp).half) (W, y) ∗ durFrags γ.raft γ.id W ∗
        slotFree γ.raft γ.id γ.gen) }}
    (App (Val (n.loc @!! go.GoType.PointerType node.ty @!! go!"Advance")) (Val #()))
  {{ RET #(); (nodeDriverChan γ id n.loc ds p ∗
      -- (2026-10-28, stage U3d) the view of the configuration: after a snapshot `Ready`,
      -- dynamically, the snapshot's (`loanCfg`), which a snapshot `Ready` has only outside the
      -- no-snapshot mode; (2026-11-24, option D) after one without, dynamically, moved to the
      -- committed log handed out
      nodeCfg γ (loanCfg γ.mode L (ca, cfg) ds.length).1 (loanCfg γ.mode L (ca, cfg) ds.length).2 ∗
      -- (D19i part 1) the floor's witness for `ds`; (D22 S-d4) after a `Ready` without a snapshot,
      -- unless one was restored since (`reqWit`)
      reqWit γ (reqOf L ds) ∗
      -- (2026-11-12) the claimed messages' tokens
      [∗list] q ∈ ms, trTokR γ.raft q.st) ∨
    -- (2026-10-29, stage U9a) or the node stopped (`done` fired first): the driver idle, its view
    -- unchanged
    (nodeStoppedRaw γ ∗ nodeDriverChan γ id n.loc ds p ∗ nodeCfg γ ca cfg) }}

end spec

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- The `dlv` halves move on past the `Ready` (`run` will recognize its record), one goes
with the receipt on `advancec`; (2026-10-29, stage U9a) or `n.done` fires: the node stopped. -/
private theorem node.Advance.wp_proofRaw : node.Advance.specRaw (GF := GF) (hG := hG) := by
  intro γ id n ds es ca cfg p' L ms Hbv
  wp_start as ⟨Hcl, Hbusy, Hrcpt, Hcfg, #HA1, Hback0⟩
  unfold nodeDriverBusy
  icases Hbusy with ⟨#Hnode, #Hdlb, -, Hesc, %d, %ce, %p, Hd1, Hd2, Hrof, %Hds, %q0, Hr1, Hr2⟩
  subst Hds
  ihave #Hnode' := Hnode
  open_node Hnode'
  imod dghostVar_update_halves (dlvAfter d ce L, p') γ.dlv (d, p) (d, p) $$ Hd1 Hd2 with ⟨Hd1, Hd2⟩
  wp_auto_lc 3
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `advancec <- struct{}{}` (D19i part 1: `advInv`, the floor raised at the rendezvous)
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, nv.advancec',
      γ.advancec, ()
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply isAdvChan_isChan $$ Hadvancec
    -- (2026-10-28, stage U3d) after a snapshot `Ready` the view goes with the payload and comes
    -- back moved (`capPay`, `capAns`)
    ihave ⟨Hpay, Hback⟩ : capPay γ L (ca, cfg) ∗
        (capAns γ (loanReq γ.mode L (ca, cfg) (dlvAfter d ce L).length) -∗
        nodeCfg γ (loanCfg γ.mode L (ca, cfg) (dlvAfter d ce L).length).1
          (loanCfg γ.mode L (ca, cfg) (dlvAfter d ce L).length).2) $$ [Hcfg]
    · cases L with
      | none =>
        cases hd : γ.mode.isDyn with
        | false =>
          isplitr
          · simp only [capPay, hd, Bool.false_eq_true, ↓reduceIte]; itrivial
          iintro -
          rw [loanCfg_static hd]
          iframe Hcfg
        | true =>
          unfold nodeCfg
          icases Hcfg with ⟨Hcap, Hccq, -⟩
          isplitl [Hcap]
          · simp only [capPay, hd, ↓reduceIte]; iexact Hcap
          iintro Hans
          simp only [capAns, loanReq, hd, ↓reduceIte]
          icases Hans with ⟨Hcap, #Hlb⟩
          iframe Hcap Hccq Hlb
      | some l =>
        unfold nodeCfg
        icases Hcfg with ⟨Hcap, Hccq, -⟩
        isplitl [Hcap]
        · simp only [capPay]; iexact Hcap
        iintro Hans
        simp only [capAns, loanReq]
        icases Hans with ⟨Hcap, #Hlb⟩
        iframe Hcap Hccq Hlb
    iapply adv_send_au γ nv.rn' id nv.advancec' (dlvAfter d ce L) L (ca, cfg)
      (dlvAfter d ce L).length q0 ms
      $$ [$Hlc1 $Hlc2 $Hlc3] Hadvancec [Hd1 Hrof Hrcpt Hpay Hback0] Hdlb Hr1 Hr2 Hesc Hcl
    · unfold advanceP
      iexists d, ce, es, p'
      iframe Hd1 Hrof Hrcpt Hpay Hback0
      isplitr
      · ipureintro; exact ⟨rfl, Hbv⟩
      iexact HA1
    inext
    iintro Hfl Hans Hreq Hesc Ht
    ihave Hcfg := Hback $$ Hans
    wp_auto
    iapply HΦ
    ileft
    iframe Hcfg Hfl Ht
    unfold nodeDriverChan
    iframe Hnode Hd2 Hdlb Hreq Hesc
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-n.done` (2026-10-29, stage U9a): the node stopped; the driver idle again, at the log
    -- handed out (both `dlv` halves moved on above, one dropped)
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, nv.done', γ.done
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan _ _ _ _ $$ Hdone
    iapply node_done_recv_au γ nv.done' _ $$ Hdone
    iintro #Hst
    wp_auto
    iapply HΦ
    iright
    iframe Hst Hcfg
    unfold nodeDriverChan
    iframe Hnode Hd2 Hdlb Hesc
    iexists q0
    iframe Hr1 Hr2
  iapply BigAndL.bigAndL_nil.2
  itrivial


end proof

/-! ## The spec, from the raw triple -/

namespace ApiImpl

section wrap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-10-28, stage U4a) A log's terms as a client sees it. -/
private theorem strip_terms (L : List EntryM) : (strip L).map LogEntry.term = L.map (·.Term') := by
  simp only [strip, List.map_map]; rfl

/-- A busy token with a snapshot's loan holds the loan's committed log. -/
private theorem busy_dlv (γn : NodeNames) (id : w64) (n : NodeH) (ds es : List EntryM)
    (p : HardStateM) (l : SnapLoan) :
    nodeDriverBusy (GF := GF) γn id n.loc ds es p (some l) ⊢
      nodeDriverBusy γn id n.loc ds es p (some l) ∗ ⌜ds = l.dlv⌝ := by
  unfold nodeDriverBusy
  iintro ⟨#Hn, #Hlb, #Hld, He, %d, %ce, %p0, H1, H2, H3, %Hds, %q, Hq1, Hq2⟩
  isplitl [He H1 H2 H3 Hq1 Hq2]
  · iframe Hn Hlb Hld He
    iexists d, ce, p0
    iframe H1 H2 H3
    isplitr; · ipureintro; exact Hds
    iexists q; iframe Hq1 Hq2
  · ipureintro; exact Hds

/-- `node.Advance.spec` from the raw triple (2026-10-28, stage U4a; the conf-change decision
switch). A1 from the skips the client recorded (`skippedIn`: a lower bound of the decision map at
which the node's decoder, which decides nothing else, rejects every conf entry past the view,
`undecFree`). After a snapshot `Ready`, the view the raw triple returns is at the loan's committed log
and its fold over the loan's decisions (`loanCfg`, `RNMode.foldCfg`, `loanDec`); the snapshot's
certificate (`snapshotCert_made_impl`) names a committed prefix of the snapshot's index at the
membership `m` after it (`confAtU`, over decisions agreeing with the loan's: `fold_agree`), so the
view is at `m`, and its lists report `m`. -/
private theorem node.wp_Advance_impl
    (hA : EtcdGrove.node.Advance.specRaw (GF := GF) (hG := hG)) :
    EtcdGrove.node.Advance.tracedSpec (GF := GF) := by
  unfold EtcdGrove.node.Advance.specRaw at hA
  unfold EtcdGrove.NodeH.loc at hA
  unfold EtcdGrove.node.Advance.tracedSpec EtcdGrove.Cluster EtcdGrove.NodeH EtcdGrove.NodeH.loc EtcdGrove.isCluster EtcdGrove.nodeConfig
    EtcdGrove.nodeDriver EtcdGrove.snapshotCert EtcdGrove.confView EtcdGrove.confAt EtcdGrove.nodeStopped
    EtcdGrove.isNode EtcdGrove.nodeAppliedLb EtcdGrove.sentTok
    EtcdGrove.readyToksClaim
  intro n γ N id0 st es L v ms Hh Hloan Hbp
  iintro %Φ ⟨#Hinit, #Hdc, #Hisn, Hdrv, Hrc, Hcfg, Hsk, Hclaim⟩ HΦ
  ihave #Hdc0 := Hdc
  iunfold isClusterU at Hdc
  icases Hdc with ⟨%Hu, -⟩
  obtain ⟨⟨c0, gd, Hmr⟩, -, -⟩ := Hu
  obtain ⟨h0, h1, Hmd0⟩ := Hmr.mode
  iunfold nodeDriver at Hdrv
  icases Hdrv with ⟨%γn, %id, %ds, %Hf, #Hci, #Hlb0, %Hd, #Htb, #Hhc, #Hkey, Htok⟩
  obtain ⟨Hnok, Hγs, Hds⟩ := Hf
  -- (2026-11-12, trace-check implementation step 1) the claim, at the driver's node's escrow
  ihave Hclaim := readyToksClaim_at n γ N γn ms Hnok $$ Htb Hclaim
  have Hmd : γn.mode = .dyn noDec (stOf c0) h0 h1 := by rw [Hnok.2.2, Hmd0]
  -- (raft-final, the design's A1) only after a `Ready` without a snapshot, A1 at raft's names;
  -- after one, the snapshot's certificate. (2026-11-24, option D of `notes/raft-restart-confpoint.md`)
  -- A1 from the view's membership and the premise's, the same at the committed log delivered
  -- (`confAt_keep_impl`; until then from the skips the client recorded, `skippedIn`)
  icases Hcfg with ⟨Hcfg, #Hcat⟩
  -- (2026-12-04, boot-pending) the committed log delivered past the view only at a view `confAt`
  -- there (`Hbp`), and at the membership `confAt` at the committed log delivered
  ihave ⟨#HA1, #HskS, #HskN⟩ : iprop(□ (⌜L = none⌝ -∗
        cfgKeepIn γn.raft γn.mode ds v.applied ds.length (stOf v.membership)) ∗
      □ (∀ l, ⌜L = some l⌝ -∗ snapshotCert γ N (snapTrip l.snap l.snap.Metadata'.ConfState'.lists)) ∗
      □ (⌜L = none⌝ -∗ (ApiImpl.confAtU γ (max v.applied st.delivered.length) v.membership ∨
        (⌜bootPend γ (max v.applied st.delivered.length) v.membership⌝ ∗
          ∃ M, ApiImpl.confAtU γ (max v.applied st.delivered.length) M))))
    $$ [Hsk]
  · cases L with
    | some l0 =>
      ihave #Hsk : snapshotCert γ N (snapTrip l0.snap l0.snap.Metadata'.ConfState'.lists) $$ [Hsk]
      · iexact Hsk
      isplitr
      · imodintro; iintro %h; cases h
      isplitr
      · imodintro; iintro %l %h; cases h; iexact Hsk
      · imodintro; iintro %h; cases h
    | none =>
      ihave #Hsk : iprop(ApiImpl.confAtU γ (max v.applied st.delivered.length) v.membership ∨
          ⌜st.delivered.length ≤ v.applied⌝) $$ [Hsk]
      · iexact Hsk
      have Hdl : st.delivered.length = ds.length := by rw [← Hds, strip_length]
      isplitr
      · imodintro
        iintro -
        rcases Nat.le_total ds.length v.applied with h | h
        · iapply cfgKeepIn_le _ _ _ _ h
        · have Hmx : max v.applied st.delivered.length = ds.length := by
            rw [Hdl]; exact Nat.max_eq_right h
          icases Hsk with (#Hsk | %Hle)
          · icases Hcat with (#Hcat | ⟨%Hbp1, -⟩)
            · ihave #Hsk' : ApiImpl.confAtU γ ds.length v.membership $$ []
              · rw [← Hmx]; iexact Hsk
              ihave #Hlbs : ApiImpl.isCommittedLogLb γ (strip ds) $$ []
              · rw [Hds]; iexact Hlb0
              icases ApiImpl.confAt_keep_impl γ c0 gd Hmr ds v.applied ds.length v.membership h
                (Nat.le_refl _) $$ [Hlbs Hcat Hsk'] with ⟨%Mk, #HMk, %HK⟩
              · iframe Hlbs Hcat Hsk'
              unfold cfgKeepIn
              iexists Mk
              rw [Hnok.1]
              iframe HMk
              ipureintro
              intro dec c0' h0' h1' hm
              rw [Hmd] at hm
              cases hm
              exact HK
            · have := Hbp rfl Hbp1
              rw [Hdl] at this
              iapply cfgKeepIn_le _ _ _ _ this
          · rw [Hdl] at Hle
            iapply cfgKeepIn_le _ _ _ _ Hle
      isplitr
      · imodintro; iintro %l %h; cases h
      · imodintro; iintro -
        icases Hsk with (#Hsk | %Hle)
        · ileft; iexact Hsk
        · rw [Nat.max_eq_left Hle]; iexact Hcat
  icases Htok with (⟨%Hh', -, -⟩ | ⟨%es0, %L0, %W, %Hh', Htok, Hdur, Hbw, #Hfr, Hfree, Hgiven⟩)
  · rw [Hh] at Hh'; cases Hh'
  rw [Hh] at Hh'
  cases Hh'
  ihave ⟨Htok, #Hn1, -⟩ := busy_isNode_lb γn id n.loc ds es st.hardState L $$ Htok
  -- the node's id is the driver's
  iunfold isNode at Hisn
  icases Hisn with ⟨%γi, -, #Hni, -⟩
  icases isNode_id_agree γn γi id id0 n.loc $$ Hn1 Hni with %Hid0
  subst Hid0
  ihave %Hdl : ⌜∀ l, L = some l → ds = l.dlv⌝ $$ [Htok]
  · cases L with
    | none => ipureintro; intro l h; cases h
    | some l =>
      icases busy_dlv γn id n ds es st.hardState l $$ Htok with ⟨-, %H⟩
      ipureintro; intro l' h; cases h; exact H
  -- (2026-10-28, the decision switch) the loan's decisions
  ihave #Hld : iprop(∀ l, ⌜L = some l⌝ → decLb γ.raft l.decs ∗ ⌜∀ D, γ.raft.dyn = some D →
      D.fold l.decs l.dlv = some (snapTrip l.snap l.snap.Metadata'.ConfState'.lists).cfgM⌝) $$ [Htok]
  · cases L with
    | none => iintro %l %h; cases h
    | some l =>
      icases nodeDriverBusy_loanDec γn id n.loc ds es st.hardState l $$ Htok with ⟨-, #HlD, %HlDf⟩
      iintro %l' %h
      cases h
      rw [← Hnok.1]
      iframe HlD
      ipureintro; exact HlDf
  -- (durability stage I-3/I-8) the recorded durable state: a half stays with the idle driver, the
  -- other goes to `run` with the batch's maps (`advanceP`)
  icases (dghostVar_fractional (GF := GF) γn.dur (st.durable, st.role)).fractional
      (1 : Qp).half (1 : Qp).half |>.1 $$ [Hdur] with ⟨Hdur, Hdur2⟩
  · rw [Qp.half_add_half]; iexact Hdur
  ihave %Hgid := EtcdGrove.isNode_id γn id n.loc $$ Hn1
  iunfold nodeConfig at Hcfg
  icases Hcfg with ⟨%γn2, %id2, %Hf2, #Hn2, #Htab2, Hcf⟩
  icases isNode_id_agree γn γn2 id id2 n.loc $$ Hn1 Hn2 with %Hid
  subst Hid
  icases nodeTabOk_agree γ n γn γn2 $$ Htb Htab2 with %Hnm
  ihave Hcf := nodeCfg_names γn2 γn Hnm.symm _ _ $$ Hcf
  iapply (hA γn id n ds es v.applied (stOf v.membership) st.hardState L ms
      (fun hL hv => by
        have h := Hbp hL (bootPend_of_V (by rw [← Hnok.1]; exact hv))
        rw [← Hds, strip_length] at h
        exact h))
      $$ [Hclaim Htok Hrc Hcf Hdur2 Hbw Hfree]
  · iframe Hinit Hclaim Htok Hcf HA1
    isplitl [Hrc]
    · rw [Hγs, ← Hds, strip_length]; iexact Hrc
    iexists (st.durable, st.role), W
    iframe Hdur2 Hbw
    rw [Hgid, Hnok.1]; iframe Hfr Hfree
  iintro !> Hpost
  icases Hpost with (⟨Hdrv, Hcf, #Hw, Htoks⟩ | ⟨#Hstp, Hdrv, -⟩)
  rotate_left
  · -- (2026-10-29, stage U9a) the node stopped
    ihave ⟨Hdrv, #Hnc⟩ := nodeDriver_isNode γn id n.loc ds st.hardState $$ Hdrv
    iapply HΦ
    iright
    isplitr
    · unfold nodeStopped
      iexists γn, id
      iframe Hnc Hstp Htb
      ipureintro; exact Hnok
    unfold nodeDriver
    iexists γn, id, ds
    isplitr
    · ipureintro; exact ⟨Hnok, Hγs, Hds⟩
    iframe Hci Hlb0 Htb Hhc Hkey
    isplitr
    · ipureintro; exact Hd
    ileft
    isplitr
    · ipureintro; rfl
    iframe Hdrv Hdur
  iapply HΦ
  ileft
  ihave Htoks : iprop([∗list] q ∈ ms, trTokR γ.raft q.st) $$ [Htoks]
  · rw [← Hnok.1]; iexact Htoks
  iframe Htoks
  isplitl [Hdrv Hdur]
  · unfold nodeDriver
    iexists γn, id, ds
    isplitr
    · ipureintro; exact ⟨Hnok, Hγs, Hds⟩
    iframe Hci Hlb0 Htb Hhc Hkey
    isplitr
    · ipureintro; exact Hd
    ileft
    isplitr
    · ipureintro; rfl
    iframe Hdrv Hdur
  cases L with
  | none =>
    simp only
    have Hlc : loanCfg γn.mode none (v.applied, stOf v.membership) ds.length =
        (max v.applied st.delivered.length, stOf v.membership) := by
      simp only [loanCfg, Hmd, RNMode.isDyn, ↓reduceIte]
      rw [← Hds, strip_length]
    rw [Hlc]
    isplitr
    · -- (U8 v2) the floor raised to the committed log handed out
      iunfold reqOf at Hw
      iunfold reqWit at Hw
      icases Hw with ⟨%x, #Hx, %Hle⟩
      unfold nodeAppliedLbU
      iright
      iexists γn.sn
      iframe Hkey
      ileft
      iunfold storFloor at Hx
      iapply monoNatLbOwn_le _ (by rw [← Hds, strip_length]; word) $$ Hx
    ihave #Hcat' := HskN $$ %trivial
    iframe Hcat'
    unfold nodeConfig
    iexists γn, id
    iframe Hn1 Htb Hcf
    ipureintro; exact ⟨Hnok, Hd, Hf2.2.2⟩
  | some l =>
    simp only
    have Hli := Hloan l rfl
    have Hdsl := Hdl l rfl
    subst Hdsl
    isplitl [Hgiven]
    · -- (U8 v2) the snapshot handed out (`storGiven`, in the busy token's)
      unfold nodeAppliedLbU
      iright
      iexists γn.sn
      iframe Hkey
      iright
      ileft
      iunfold storGiven at Hgiven
      rw [← Hds, strip_length, Hli]
      iexact Hgiven
    icases Hld $$ %l %rfl with ⟨#HlD, %HlDf⟩
    ihave #Hcert := HskS $$ %l %rfl
    icases ApiImpl.snapshotCert_made_impl γ N _ $$ [Hdc0 Hcert] with ⟨%L', %m, #HL', #Ha, -, %P⟩
    · iframe Hdc0 Hcert
    obtain ⟨HL'len, -, -⟩ := P
    -- C2: the certificate gives well-formed lists. The actual loan, unlike an arbitrary
    -- certified report from inside the boot window, also fixes the fold to those lists.
    iunfold snapshotCert at Hcert
    icases Hcert with ⟨-, %Lk, %Mk, -, -, %Hk, -⟩
    have Hok := (Hk.2.2.2 Hmr.1.2.2.2.2.1).2.1
    ihave #Ha' := Ha
    iunfold confAtU at Ha'
    icases Ha' with ⟨%l1, %M1, #H1, #HM1, %P1⟩
    obtain ⟨hk1, c1, g1, hm1, hf1⟩ := P1
    icases isCommittedLogLb_agree_impl γ st.delivered l1 $$ [Hlb0 H1] with %Hcmp
    · iframe Hlb0 H1
    icases decLb_compat γ.raft l.decs M1 $$ [HlD HM1] with %Hcp
    · iframe HlD HM1
    have HD : γ.raft.dyn = some (DynCfg.ofFold noDec (stOf c0) h0) := Hmr.1.2.2.1
    have Hf0 := HlDf _ HD
    rw [Hmr.fold _ HD l.decs l.dlv] at Hf0
    obtain ⟨x, Hx, Hcfg⟩ := Option.map_eq_some_iff.1 Hf0
    obtain ⟨Hcl, Hal⟩ := lists_of_cfgM _ x Hok Hcfg.symm
    have Hlen : st.delivered.length = L'.length := by
      rw [← Hds, strip_length, Hli, HL'len]; rfl
    have Hx' : decFold l.decs c0 (st.delivered.take L'.length) = some x := by
      rw [← Hlen, List.take_length, ← Hds]; exact Hx
    have Hxm : x = m := fold_agree Hmr hm1 Hcp Hcmp (by omega) hk1 Hx' hf1
    subst Hxm
    have Hfold : cfgFold (effDec noDec l.decs) (stOf c0) l.dlv = some (stOf x) := by
      rw [cfgFold_decs l.decs c0 Hmr.valid l.dlv, Hx]; rfl
    have Hlc : loanCfg γn.mode (some l) (v.applied, stOf v.membership) l.dlv.length =
        (uint.nat l.snap.Metadata'.Index', stOf x) := by
      unfold loanCfg
      simp only
      rw [ite_eq_left Hd, Hmd]
      simp only [RNMode.foldCfg, Hfold, Option.getD_some, Hli]
    rw [Hlc]
    have Hmv : x.Valid := decFold_valid M1 c1 x _ hm1.valid hf1
    iexists x
    isplitl [Hcf]
    · isplitl [Hcf]
      · unfold nodeConfig
        iexists γn, id
        iframe Hn1 Htb Hcf
        ipureintro; exact ⟨Hnok, Hd, Hmv.2⟩
      rw [show uint.nat l.snap.Metadata'.Index' = L'.length from HL'len.symm]
      ileft; iexact Ha
    isplitr
    · rw [show uint.nat l.snap.Metadata'.Index' = L'.length from HL'len.symm]
      iexact Ha
    ipureintro
    obtain ⟨c1', c2, c3, c4⟩ := Hcl
    exact ⟨c1', c2, c3, c4, Hal⟩


end wrap

end ApiImpl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **`node.Advance.tracedSpec`, proved** (for every cluster): the one proof of `node.Advance`. -/
theorem node.Advance.tracedSpec_proof :
    node.Advance.tracedSpec (GF := GF) (hG := hG) :=
  ApiImpl.node.wp_Advance_impl (node.Advance.wp_proofRaw)

end proof

end EtcdGrove
end Perennial
