/-
Proof of `Spec/go_etcd_io/etcd/client/v3/concurrency/Election__Campaign.lean`. Lean-first (no Rocq
counterpart).

The transaction (`campaignTxn`) is `tryAcquire`'s without the owner get: it creates the key with
the value at `r`, or finds it (`Responses[0]`), its create revision becoming `leaderRev`, and its
value either the proposal's or replaced by `Proclaim` (whose `ProclaimStep` gives the value,
`proclaimStep_guard`). `waitDeletes(leaderRev - 1)` then gives a state at `R` with no key created
before `leaderRev`: the key is there with that create revision (`leaderAt`) or not
(`campaignLost`); `Campaign` does not look.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.Contender
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Election__Campaign
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Election__Proclaim
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Election__Resign
public import Spec.go_etcd_io.etcd.client.v3.concurrency.waitDeletes
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Session__Client
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Session__Lease
public import Spec.go_etcd_io.etcd.client.v3.Client__Ctx
public import Spec.go_etcd_io.etcd.client.v3.CreateRevision
public import Spec.go_etcd_io.etcd.client.v3.Compare
public import Spec.go_etcd_io.etcd.client.v3.WithLease
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Spec.go_etcd_io.etcd.client.v3.OpGet
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseRange
public import Perennial.Proof.fmt
public import Proof.go_etcd_io.raft.v3.FrameH
public import Perennial.Proof.fmt.Link
public import Proof.fmt.SprintfPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

theorem campaignTxn_under (pfx key val : GoString) (lease : w64) (hk : pfx <+: key) :
    (campaignTxn key val lease).Under pfx := by
  obtain ⟨hkk, hke, -⟩ := keyOp_fields key
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [campaignTxn, List.mem_singleton] at hc
    subst hc
    exact keyRangeUnder_key pfx key hk
  · intro op hop
    simp only [campaignTxn, List.mem_singleton] at hop
    subst hop; exact hk
  · intro op hop
    simp only [campaignTxn, List.mem_singleton] at hop
    subst hop
    show KeyRangeUnder pfx (keyOp key).key (keyOp key).base.rangeEnd
    rw [hkk, hke]; exact keyRangeUnder_key pfx key hk

/-- The comparison held: the key was absent, the transaction put it (a write, at `r`). -/
theorem campaignTxn_then (key val : GoString) (lease r : w64) (s : List EtcdKv)
    (hpos : ∀ v ∈ s, 0 < sint.Z v.createRev)
    (h : (runTxn r s (campaignTxn key val lease)).1 = true) :
    (runTxn r s (campaignTxn key val lease)).2.1 = putKv r key val lease s ∧
    txnWrote (runTxn r s (campaignTxn key val lease)).2.2 = true ∧
    (runTxn r s (campaignTxn key val lease)).2.2 = [.put] ∧
    HasKeyValAt key r val (putKv r key val lease s) := by
  have habs : ∀ v ∈ s, v.key ≠ key := by
    intro v hv hvk
    have := acquire_cmp_present key s hpos ⟨v, hv, hvk⟩
    have h' : (campaignTxn key val lease).cmps.all (cmpHolds s) = true := h
    simp only [campaignTxn, createGuard, List.all_cons, List.all_nil, Bool.and_true] at h'
    rw [this] at h'; cases h'
  have hok : (campaignTxn key val lease).cmps.all (cmpHolds s) = true := by
    simp only [campaignTxn, createGuard, List.all_cons, List.all_nil, Bool.and_true]
    exact acquire_cmp_absent key s habs
  have e : runTxn r s (campaignTxn key val lease) = (true, putKv r key val lease s, [.put]) := by
    simp only [runTxn, hok, TxnModel.branch, ite_true]
    simp [campaignTxn, runOps, applyTxnOp]
  rw [e]
  have hfind : s.find? (fun v => decide (v.key = key)) = none := by
    rw [List.find?_eq_none]; intro v hv; simpa using habs v hv
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold putKv; rw [hfind]
  exact ⟨_, btInsert_self_mem _ _, rfl, rfl, rfl⟩

/-- The comparison failed: the key was present, nothing written, the key got. -/
theorem campaignTxn_else (key val : GoString) (lease r : w64) (s : List EtcdKv)
    (h : (runTxn r s (campaignTxn key val lease)).1 = false) :
    (∃ v ∈ s, v.key = key) ∧ (runTxn r s (campaignTxn key val lease)).2.1 = s ∧
    txnWrote (runTxn r s (campaignTxn key val lease)).2.2 = false ∧
    (runTxn r s (campaignTxn key val lease)).2.2 =
      [.range (rangeSel s (keyOp key)) (rangeIn s (keyOp key)).length] := by
  have hpres : ∃ v ∈ s, v.key = key := by
    refine Classical.byContradiction fun hn => ?_
    have habs : ∀ v ∈ s, v.key ≠ key := fun v hv hvk => hn ⟨v, hv, hvk⟩
    have := acquire_cmp_absent key s habs
    have h' : (campaignTxn key val lease).cmps.all (cmpHolds s) = false := h
    simp only [campaignTxn, createGuard, List.all_cons, List.all_nil, Bool.and_true] at h'
    rw [this] at h'; cases h'
  have hok : (campaignTxn key val lease).cmps.all (cmpHolds s) = false := h
  have e : runTxn r s (campaignTxn key val lease) = (false, s,
      [.range (rangeSel s (keyOp key)) (rangeIn s (keyOp key)).length]) := by
    simp only [runTxn, hok, TxnModel.branch]
    simp [campaignTxn, runOps, applyTxnOp]
  rw [e]
  exact ⟨hpres, rfl, rfl, rfl⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

set_option hygiene false in
/-- `waitDeletes(ctx, client, e.keyPrefix, e.leaderRev-1)` and `Campaign`'s return (on an error,
the `select` on `ctx.Done()`), with `e.leaderRev = lr`, `e.hdr = hd`, and `Hr` the fact that
revision `wr` is reached. Its three uses: the key already held, with the value (`lr` its
`CreateRevision`); the key already held, after `Proclaim` (`wr`, `hd` from `Proclaim`); the key
created by the transaction (`lr = wr`, its revision). -/
local macro "campaign_wait" lr:term:max wr:term:max hd:term:max Hr:ident : tactic => `(tactic| (
    wp_apply hWD ctx cs client pfx (($lr) - W64 1) ($wr) $$ [Hlt $(frameH `Hcl) $(frameH `Hctx) $(frameH `HctxC) $(frameH Hr.getId)] as %werr ⟨Hlt, Hwd⟩
    · iframe Hlt; ipureintro; exact ⟨Hpfx, Hpl, by have := HREV.1; word⟩
    icases Hwd with (%Hwne | ⟨%Hwnil, %R, %sw, #HRR, #Hsw, %Hw⟩)
    · obtain ⟨e', rfl⟩ : ∃ e', werr = GoInterface.ok e' := by
        cases werr with
        | nil => exact absurd rfl Hwne
        | ok e' => exact ⟨e', rfl⟩
      (try wp_auto)
      ihave HΦ' : iprop(∀ st' : ElectionSt, electionState e s st' -∗ levelTok 0 -∗ Φ #(GoInterface.ok e')) $$ [HΦ]
      · iintro %st' Hst' Hlt
        iapply HΦ
        iframe Hlt
        iright
        isplitr
        · ipureintro; intro h; cases h
        iexists st'
        iexact Hst'
      ihave #Hctx2 := Hctx
      iNamed Hctx2
      wp_apply HDone as %dch %γd #Hdone
      wp_apply_core chan.wp_select_nonblocking_alt [iprop(True)]
          iprop(e_ptr ↦ e ∗ client_ptr ↦ client ∗ err_ptr ↦ (GoInterface.ok e' : GoInterface) ∗
            structFieldRef Election go!"leaderKey" e ↦ key ∗
            structFieldRef Election go!"leaderRev" e ↦ ($lr) ∗
            structFieldRef Election go!"leaderSession" e ↦ s ∗
            structFieldRef Election go!"hdr" e ↦ ($hd) ∗ «$res0_ptr» ↦ interface.nil ∗
            (∀ st' : ElectionSt, electionState e s st' -∗ levelTok 0 -∗ Φ #(GoInterface.ok e')) ∗ levelTok 0)
          $$ [] [e client err Hk Hrv Hls Hh «$res0» HΦ' Hlt] []
      · iapply BigSepL2.bigSepL2_singleton.2
        iintro ⟨e, client, err, Hk, Hrv, Hls, Hh, «$res0», HΦ', Hlt⟩
        simp only [chan.nonblockingAltClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, γd
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply context.isContextDone_is_chan $$ Hdone
        iapply context.isContextDone_nonblocking_receive _ _ _ _ _ $$ Hdone
        isplit
        · iintro -
          (try wp_auto)
          wp_apply hCtx client (GoInterface.ok cctx) $$ [$(frameH `Hcv) $(frameH `Hctxf)]
          ihave #H0 : etcdReached (GF := GF) (W64 0) $$ []
          · iapply etcdReached_zero
          wp_apply hResign e s γ client id pfx ⟨key, ($lr), s, ($hd)⟩ cctx ccs (W64 0)
            $$ [$(frameH `Hpkg) Hlt $(frameH `He) Hk Hrv Hls Hh $(frameH `Hcctx) $(frameH `HcctxC) $(frameH `H0)] as %rerr ⟨Hlt, Hres⟩
          · unfold electionState; iframe; ipureintro; exact ⟨Or.inr rfl, Hkey28⟩
          (try wp_auto)
          icases Hres with (⟨-, Hst'⟩ | ⟨-, %hdr'', Hst', -⟩ | ⟨-, Hst'⟩) <;> iapply HΦ' $$ Hst' Hlt
        · iframe
      · iframe
      · iintro ⟨e, client, err, Hk, Hrv, Hls, Hh, «$res0», HΦ', Hlt⟩ -
        (try wp_auto)
        iapply HΦ' $$ %(⟨key, ($lr), null, ($hd)⟩ : ElectionSt) [Hk Hrv Hls Hh] Hlt
        unfold electionState
        iframe
        ipureintro; exact ⟨Or.inl rfl, Hkey28⟩
    subst Hwnil
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists key, ($lr), r, ($wr), R, hdr
    isplitl [Hk Hrv Hls Hh]
    · unfold electionState; iframe; ipureintro; exact ⟨Or.inr rfl, Hkey28⟩
    isplitr
    · unfold hdrRevAt; iframe HRev; ipureintro; exact Hhdr
    iframe HRR HKV'
    isplitl [Horigin]
    · iexact Horigin
    have Hmin : ∀ w ∈ sw, sint.Z ($lr) ≤ sint.Z w.createRev := by
      intro w hw
      have h1 := Hw.2 w hw
      have h2 : sint.Z (($lr) - W64 1) = sint.Z ($lr) - 1 := by have := HREV.1; word
      omega
    isplitr
    · by_cases hh : HasKeyAt key ($lr) sw
      · ileft; unfold leaderAt lockedAt; iexists sw; iframe Hsw; ipureintro; exact ⟨hh, Hmin⟩
      · iright; unfold campaignLost; iexists sw; iframe Hsw; ipureintro; exact ⟨hh, Hmin⟩
    ipureintro
    exact ⟨Hpk, HREV.1, HREV.2.1, Hlo_r, HREV.2.2, Hw.1⟩
  ))

theorem Election.Campaign.wp_proof_at [HasExt reflectExt] (C : Loc → GoString → IProp GF) [∀ cl pfx, Persistent (C cl pfx)]
    (getOps : ∀ cl pfx, C cl pfx ⊢ contenderOps cl pfx)
    (hCl : Session.Client.spec (GF := GF) (hG := hG))
    (hLe : Session.Lease.spec (GF := GF) (hG := hG))
    (hCR : EtcdGrove.CreateRevision.spec (GF := GF) (hG := hG))
    (hCmp : EtcdGrove.Compare.spec (GF := GF) (hG := hG))
    (hWL : EtcdGrove.WithLease.spec (GF := GF) (hG := hG))
    (hPut : EtcdGrove.OpPut.spec (GF := GF) (hG := hG))
    (hGet : EtcdGrove.OpGet.spec (GF := GF) (hG := hG))
    (hGRR : EtcdGrove.ResponseOp.GetResponseRange.spec (GF := GF) (hG := hG))
    (hProclaim : Election.Proclaim.specAt (GF := GF) (hG := hG) C)
    (hResign : Election.Resign.specAt (GF := GF) (hG := hG) C)
    (hWD : waitDeletes.specAt (GF := GF) (hG := hG) C)
    (hCtx : Client.Ctx.spec (GF := GF) (hG := hG)) :
    Election.Campaign.specAt (GF := GF) (hG := hG) C := by
  intro e s γ client id pfx st ctx cs pv lo
  wp_start as ⟨Hlt, #He, Hst, #Hctx, #HctxC, #Hlo, %Hvl⟩
  ihave #He' := He
  iunfold isElection at He'
  icases He' with ⟨#Hes, #Hepfx, ⟨%Hpfx, %Hpl⟩, #Hsess, #Hcl⟩
  iunfold electionState at Hst
  icases Hst with ⟨Hk, Hrv, Hls, Hh, %Hsess0⟩
  wp_auto
  wp_apply hCl s γ client id $$ [$Hpkg $Hsess]
  (try wp_auto)
  wp_apply hLe s γ client id $$ [$Hpkg $Hsess]
  (try wp_auto)
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %sla ⟨Hargs, -⟩
  (try wp_auto)
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  -- the real `fmt.Sprintf` (Perennial's `fmt.wp_Sprintf`): a `string` and an `int64` (the fork
  -- converts the `LeaseID`, a named `int64` without methods, which `fmt` formats by reflection)
  wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%s%x"
    [.dir none _root_.Perennial.fmt.verb_s, .dir none _root_.Perennial.fmt.verb_x] _ _ _ _
    (by fmt_encode) ?fits ?pa $$ [$Hfmt $Hargs] as %key ⟨Hargs, %Hkey⟩
  case pa =>
    rw [show sint.nat (W64 (0 + 1)) = 1 by rfl]
    simp only [List.set_cons_succ, List.set_cons_zero]
    exact .str pfx _ _ (.int _ _ _ _ (.int64 id) .nil)
  case fits => fmt_fits
  have Hkey' : key = pfx ++ _root_.Perennial.fmt.hexPad 0 (sint.Z id) := by
    simp (config := { decide := true }) [_root_.Perennial.fmt.dirOutFn, Hkey, _root_.Perennial.fmt.render]
  have Hpk : pfx <+: key := by rw [Hkey']; exact List.prefix_append _ _
  -- the key is the prefix and the lease in hexadecimal: at most `pfx.length + 17` bytes
  have Hkb : key.length ≤ pfx.length + 17 := by
    have := fmt.length_hexPad_zero_le (sint.Z id) (by word)
    rw [Hkey', List.length_append]; omega
  have Hkey28 : key.length ≤ 2 ^ 28 := by omega
  (try wp_auto)
  ihave #Hcv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_apply hCR key $$ [$Hcv] as %c0 #Hc0
  (try wp_auto)
  wp_apply hCmp c0 _ go!"=" .eq _ (.num (W64 0)) $$ [$Hcv $Hc0] as %c1 #Hc1
  · ipureintro
    refine ⟨by simp [cmpOpOf], ?_⟩
    simp [cmpKeyM, cmpArgOf]
  (try wp_auto)
  wp_apply wp_slice_literal (l := [c1])
  isplitr
  · ipureintro; rfl
  iintro %slC ⟨HslC, -⟩
  ipersist HslC
  ihave Hcl' := getOps client pfx $$ Hcl
  iunfold contenderOps at Hcl'
  icases Hcl' with ⟨%kv, %cctx, %ccs, #HKV, #Hctxf, #Hcctx, #HcctxC, -, #HTxn, -⟩
  (try wp_auto)
  iunfold isContenderTxnKV at HTxn
  wp_apply HTxn $$ %ctx %cs [$Hctx $HctxC] as %t ⟨%B, HB, #HBs⟩
  iunfold contenderBuilder at HBs
  icases HBs with ⟨#HIf, #HThen, #HElse, #HCommit, -⟩
  wp_apply_raw HIf $$ %TxnBuild.empty %(slice.mk slC (W64 (go.arrayLiteralSize [KeyedElement none (ElementExpression go_etcd_io.etcd.client.v3.Cmp.ty #c1)])) (W64 (go.arrayLiteralSize [KeyedElement none (ElementExpression go_etcd_io.etcd.client.v3.Cmp.ty #c1)]))) %([createGuard key (W64 0)] : List CmpModel) [$HB]
  · isplitl
    · unfold cmpsAt
      iexists [c1]
      iframe HslC
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %c %mm %Hc %Hmm
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hc Hmm; subst Hc Hmm; unfold createGuard; iexact Hc1
      · simp at Hc
    · ipureintro; simp [TxnBuild.empty]
  inext
  iintro HB
  (try wp_auto)
  wp_apply hLe s γ client id $$ [$Hpkg $Hsess]
  (try wp_auto)
  wp_apply hWL id $$ [$Hcv] as %f0 #Hf0
  (try wp_auto)
  wp_apply wp_slice_literal (l := [f0])
  isplitr
  · ipureintro; rfl
  iintro %slo ⟨Hslo, -⟩
  ipersist Hslo
  (try wp_auto)
  ihave #Hopts : optsAt (GF := GF) _ [withLeaseM id] $$ []
  · unfold optsAt
    iexists [f0]
    iframe Hslo
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hf Hg; subst Hf Hg; iexact Hf0
    · simp at Hf
  wp_apply hPut key pv _ [withLeaseM id] $$ [$Hcv $Hopts] as %opPut #HopPut
  · ipureintro; exact putLeaseOp_not_panics key pv id
  (try wp_auto)
  wp_apply wp_slice_literal (l := [opPut])
  isplitr
  · ipureintro; rfl
  iintro %slT ⟨HslT, -⟩
  ipersist HslT
  (try wp_auto)
  wp_apply_raw HThen $$ %_ %_ %([opPutModel key pv [withLeaseM id]] : List OpFull) %([.put key pv id] : List TxnOp) [$HB]
  · isplitl
    · unfold opsAt
      iexists [opPut]
      iframe HslT
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %v %o %Hv %Ho
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hv Ho; subst Hv Ho; iexact HopPut
      · simp at Hv
    · ipureintro
      refine ⟨?_, rfl, rfl⟩
      simp only [List.map_cons, List.map_nil, putLeaseOp_txnOpOf]
  inext
  iintro HB
  (try wp_auto)
  ihave #Hnil := optsAt_nil (GF := GF)
  wp_apply hGet key slice.nil [] $$ [$Hcv $Hnil] as %opKey #HopKey
  · ipureintro; exact keyOp_not_panics
  (try wp_auto)
  wp_apply wp_slice_literal (l := [opKey])
  isplitr
  · ipureintro; rfl
  iintro %slE ⟨HslE, -⟩
  ipersist HslE
  (try wp_auto)
  wp_apply_raw HElse $$ %_ %_ %([keyOp key] : List OpFull) %([.get (keyOp key)] : List TxnOp) [$HB]
  · isplitl
    · unfold opsAt
      iexists [opKey]
      iframe HslE
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %i %v %o %Hv %Ho
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hv Ho; subst Hv Ho
        unfold keyOp; iexact HopKey
      · simp at Hv
    · ipureintro
      refine ⟨?_, rfl⟩
      simp only [List.map_cons, List.map_nil, keyOp_txnOpOf]
  inext
  iintro HB
  (try wp_auto)
  ihave HB := txnBuild_conv B _ ({ model := campaignTxn key pv id, cif := true, cthen := true, celse := true } : TxnBuild) (by rfl) $$ HB
  wp_apply HCommit $$ %({ model := campaignTxn key pv id, cif := true, cthen := true, celse := true } : TxnBuild) %lo [$Hlt $HB $Hlo] as %resp %err ⟨Hlt, Hres⟩
  · (try iframe Hlt)
    ipureintro
    exact ⟨campaignTxn_under pfx key pv id Hpk, campaignTxn_size key pv id (by omega) Hvl, .campaign key pv id⟩
  iunfold txnCommitResultTok at Hres
  icases Hres with (%Hne | ⟨%Heq, %r, %s0, #Hresp, #Hr, %Hrr, #Hts, Htok⟩)
  · obtain ⟨e', rfl⟩ : ∃ e', err = GoInterface.ok e' := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e' => exact ⟨e', rfl⟩
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    isplitr
    · ipureintro; exact Hne
    iexists st
    unfold electionState
    iframe
    ipureintro; exact Hsess0
  subst Heq
  have hm : ({ model := campaignTxn key pv id, cif := true, cthen := true, celse := true } :
      TxnBuild).model = campaignTxn key pv id := rfl
  rw [hm]
  ihave %hpos := txnStates_createRev_pos pfx r s0 _ _ $$ Hts
  obtain ⟨Hlo_r0, Hr0, Hrmax, Hwf0⟩ := Hrr
  have Hlo_r := Hlo_r0 rfl
  iunfold txnRespAt at Hresp
  icases Hresp with ⟨%hdr, %rsl, %ps, #HH, %Hhdr, #HRev, #HSucc, #HR, #Hps, %Hlens, #Hops⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hps
  (try wp_auto)
  obtain hok | hok : (runTxn r s0 (campaignTxn key pv id)).1 = false ∨
      (runTxn r s0 (campaignTxn key pv id)).1 = true := by
    cases (runTxn r s0 (campaignTxn key pv id)).1 <;> simp
  · obtain ⟨⟨v, hv, hvk⟩, h1, h2, h3⟩ := campaignTxn_else key pv id r s0 hok
    have hb : (campaignTxn key pv id).branch false = [.get (keyOp key)] := rfl
    simp only [h2, h1, hok, hb] at Hlens ⊢
    simp only [h3] at Hlens ⊢
    have hok' : [createGuard key (W64 0)].all (cmpHolds s0) = false := hok
    rw [hok']
    (try wp_auto)
    ihave #Hs := txnStates_read pfx r s0 s0 $$ Hts
    ihave %Hrevs := etcdState_revs r pfx s0 $$ Hs
    obtain ⟨p0, hp0⟩ : ∃ p, ps[0]? = some p :=
      ⟨ps[0]'(by simp at Hlens; omega), List.getElem?_eq_getElem _⟩
    have h0 : sint.Z (W64 0) = 0 := by decide
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rsl.len by
      rw [h0]; have := len_eq_sint _ _ Hlen; simp at Hlens; omega))]
    wp_apply wp_load_slice_index rsl (sint.Z (W64 0)) ps _ p0 (by decide) $$ [Hps] as -
    · iframe Hps; ipureintro; exact hp0
    ihave #Hop0 := Hops $$ %0 %p0 %(TxnOp.get (keyOp key)) %(TxnOpResult.range (rangeSel s0 (keyOp key)) (rangeIn s0 (keyOp key)).length) %hp0 %rfl %rfl
    iunfold txnOpRespAt at Hop0
    icases Hop0 with ⟨%Hpnn, %u, #Hu, %w, %rr, %Huw, #Hw, %Hrrnn, #Hrr⟩
    subst Huw
    ihave #Hpbi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
    · iPkgInit
    wp_apply hGRR p0 w rr $$ [$Hpbi $Hu $Hw]
    · ipureintro; exact Hpnn
    iunfold rangeRespAt at Hrr
    icases Hrr with ⟨%ksl, %kps, %kvs, #HK, #Hkps, #Hkv, %Hokv, -⟩
    obtain rfl := (keyOp_kvs pfx key s0 kvs Hwf0 Hokv).2 v hv hvk
    iunfold kvPtrsAt at Hkv
    icases Hkv with ⟨%Hkl, #Hkv⟩
    obtain ⟨kp, rfl⟩ : ∃ kp, kps = [kp] := by
      match kps, Hkl with
      | [kp], _ => exact ⟨kp, rfl⟩
    ihave #Hkp := Hkv $$ %0 %kp %v %rfl %rfl
    ihave %Hklen := ownSlice_len _ _ _ $$ Hkps
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z ksl.len by
      rw [h0]; have := len_eq_sint _ _ Hklen; simp at this; omega))]
    wp_apply wp_load_slice_index ksl (sint.Z (W64 0)) [kp] _ kp (by decide) $$ [Hkps] as -
    · iframe Hkps; ipureintro; rfl
    iunfold kvValAt at Hkp
    icases Hkp with ⟨%kks, %kvsl, -, -, #Hcr, -, -, #Hval, #Hvsl, -⟩
    (try wp_auto)
    wp_apply wp_bytes_to_string kvsl v.value DFrac.discard $$ [$Hvsl] as -
    (try wp_auto)
    obtain ⟨hc0, hc1, hc2, -⟩ := Hrevs v hv
    ihave Horigin : iprop(∃ (t : Loc) (fresh : Bool), acquisition (GF := GF) pfx key id v.createRev t fresh) $$ []
    · iexists resp, false
      unfold acquisition
      iframe HSucc
      isplitr
      · ipureintro; exact Hkey'
      iapply acquisitionState_reuse pfx key v.createRev r s0 ⟨v, hv, hvk, rfl⟩ $$ Hs
    have Hcr_r : sint.Z v.createRev ≤ sint.Z r := Int.le_trans hc1 hc2
    wp_if_destruct
    · -- the same value: it is the proposal at `r`
      ihave #HKV' : keyValAt (GF := GF) pfx key v.createRev v.value r $$ []
      · unfold keyValAt; iexists s0; iframe Hs; ipureintro; exact ⟨v, hv, hvk, rfl, rfl⟩
      have HREV : 0 < sint.Z (v.createRev) ∧ sint.Z (v.createRev) ≤ sint.Z r ∧ sint.Z r ≤ sint.Z (r) := ⟨hc0, Hcr_r, Int.le_refl _⟩
      (try wp_auto)
      campaign_wait v.createRev r st.hdr Hr
    · -- a different value: `Proclaim`
      ihave Hst : electionState (GF := GF) e s ⟨key, v.createRev, s, st.hdr⟩ $$ [Hk Hrv Hls Hh]
      · unfold electionState; iframe; ipureintro; exact ⟨Or.inr rfl, Hkey28⟩
      wp_apply hProclaim e s γ client id pfx ⟨key, v.createRev, s, st.hdr⟩ ctx cs pv r
        $$ [$Hlt $Hpkg $He $Hst $Hctx $HctxC $Hr] as %perr ⟨Hlt, Hpr⟩
      · (try iframe Hlt)
        ipureintro; exact Hvl
      icases Hpr with (⟨%Hpn, %hdr', Hst, Hfact⟩ | ⟨#Herr, Hrest⟩ | ⟨%Hpne, Hst⟩)
      · obtain ⟨rfl, -⟩ := Hpn
        icases Hfact with (%Hnp | ⟨%r', #Hhr', #Hr', #Hpc, %Hrr'⟩)
        · exact absurd Hpk Hnp
        iunfold proclaimedAt at Hpc
        icases Hpc with ⟨%sp0, %sp, -, #Hsp, %Hstep⟩
        obtain ⟨-, Hkv'⟩ := proclaimStep_guard key v.createRev pv id r' sp0 sp Hstep hc0
        ihave #HKV' : keyValAt (GF := GF) pfx key v.createRev pv r' $$ []
        · unfold keyValAt; iexists sp; iframe Hsp; ipureintro; exact Hkv'
        iunfold electionState at Hst
        icases Hst with ⟨Hk, Hrv, Hls, Hh, -⟩
        (try wp_auto)
        have HREV : 0 < sint.Z (v.createRev) ∧ sint.Z (v.createRev) ≤ sint.Z r ∧ sint.Z r ≤ sint.Z (r') := ⟨hc0, Hcr_r, Hrr'⟩
        (try wp_auto)
        campaign_wait v.createRev r' hdr' Hr'
      · -- `ErrElectionNotLeader`: `Resign`, return the error
        iunfold isPkgErr at Herr
        icases Herr with ⟨-, %Hpne⟩
        obtain ⟨e', rfl⟩ : ∃ e', perr = GoInterface.ok e' := by
          cases perr with
          | nil => exact absurd rfl Hpne
          | ok e' => exact ⟨e', rfl⟩
        ihave Hst : iprop(∃ st'' : ElectionSt, electionState (GF := GF) e s st'') $$ [Hrest]
        · icases Hrest with (⟨-, Hst⟩ | ⟨-, Hst, -⟩) <;> iexists _ <;> iexact Hst
        icases Hst with ⟨%st'', Hst⟩
        (try wp_auto)
        wp_apply hResign e s γ client id pfx st'' ctx cs r $$ [$Hlt $Hpkg $He $Hst $Hctx $HctxC $Hr] as %rerr ⟨Hlt, Hres⟩
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        iright
        isplitr
        · ipureintro; intro h; cases h
        icases Hres with (⟨-, Hst'⟩ | ⟨-, %hdr'', Hst', -⟩ | ⟨-, Hst'⟩) <;> iexists _ <;> iexact Hst'
      · obtain ⟨e', rfl⟩ : ∃ e', perr = GoInterface.ok e' := by
          cases perr with
          | nil => exact absurd rfl Hpne
          | ok e' => exact ⟨e', rfl⟩
        (try wp_auto)
        wp_apply hResign e s γ client id pfx _ ctx cs r $$ [$Hlt $Hpkg $He $Hst $Hctx $HctxC $Hr] as %rerr ⟨Hlt, Hres⟩
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        iright
        isplitr
        · ipureintro; intro h; cases h
        icases Hres with (⟨-, Hst'⟩ | ⟨-, %hdr'', Hst', -⟩ | ⟨-, Hst'⟩) <;> iexists _ <;> iexact Hst'
  · obtain ⟨h1, h2, h3, hkv⟩ := campaignTxn_then key pv id r s0 hpos hok
    have hb : (campaignTxn key pv id).branch true = [.put key pv id] := rfl
    simp only [h2, h1, hok, hb] at Hlens ⊢
    simp only [h3] at Hlens ⊢
    have hok' : [createGuard key (W64 0)].all (cmpHolds s0) = true := hok
    rw [hok']
    ihave #Hs := txnStates_after pfx r s0 _ $$ Hts
    ihave Horigin : iprop(∃ (t : Loc) (fresh : Bool), acquisition (GF := GF) pfx key id r t fresh) $$ [Htok]
    · iexists resp, true
      unfold acquisition
      iframe HSucc
      isplitr
      · ipureintro; exact Hkey'
      unfold txnStates
      simp only [↓reduceIte]
      icases Hts with ⟨#Hpre, -⟩
      obtain ⟨v, hv, hvk, hvc, -⟩ := hkv
      iapply acquisitionState_create pfx key pv id r s0 Hr0 ⟨v, hv, hvk, hvc⟩ $$ [$Hpre $Hs $Htok]
    ihave #HKV' : keyValAt (GF := GF) pfx key r pv r $$ []
    · unfold keyValAt; iexists _; iframe Hs; ipureintro; exact hkv
    have HREV : 0 < sint.Z (r) ∧ sint.Z (r) ≤ sint.Z r ∧ sint.Z r ≤ sint.Z (r) := ⟨Hr0, Int.le_refl _, Int.le_refl _⟩
    (try wp_auto)
    campaign_wait r r st.hdr Hr

theorem Election.Campaign.wp_proof [HasExt reflectExt] (hCl : Session.Client.spec (GF := GF) (hG := hG))
    (hLe : Session.Lease.spec (GF := GF) (hG := hG))
    (hCR : EtcdGrove.CreateRevision.spec (GF := GF) (hG := hG))
    (hCmp : EtcdGrove.Compare.spec (GF := GF) (hG := hG))
    (hWL : EtcdGrove.WithLease.spec (GF := GF) (hG := hG))
    (hPut : EtcdGrove.OpPut.spec (GF := GF) (hG := hG))
    (hGet : EtcdGrove.OpGet.spec (GF := GF) (hG := hG))
    (hGRR : EtcdGrove.ResponseOp.GetResponseRange.spec (GF := GF) (hG := hG))
    (hProclaim : Election.Proclaim.spec (GF := GF) (hG := hG))
    (hResign : Election.Resign.spec (GF := GF) (hG := hG))
    (hWD : waitDeletes.spec (GF := GF) (hG := hG))
    (hCtx : Client.Ctx.spec (GF := GF) (hG := hG)) :
    Election.Campaign.spec (GF := GF) (hG := hG) :=
  Election.Campaign.wp_proof_at isEtcdMutexClient contenderOps_full
    hCl hLe hCR hCmp hWL hPut hGet hGRR hProclaim hResign hWD hCtx

end proof

end concurrency
end EtcdGrove
end Perennial
