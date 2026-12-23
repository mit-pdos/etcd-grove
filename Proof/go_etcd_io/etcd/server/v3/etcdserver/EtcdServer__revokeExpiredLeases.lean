/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__revokeExpiredLeases.lean`
(revoke-open pass 2, 2026-11-06; `notes/revoke-open-plan.md`). Lean-first (no Rocq counterpart).

The thread levels (`RevokeCtx.lean`'s header): the caller lends level 1 to the round's `GoAttach`
and borrows the outer pool `B` with level 2 for its `wgMu` slot. The outer goroutine (levels 1–3
of its token) borrows `raftPool` with level 1 for `Logger()`, `B` with level 2 for its loop
(`wgMu` for its `GoAttach`es, the read loop's lock for `ensureLeadership`), and gives
`ensureLeadership` level 3; it lends level 1 to each inner `GoAttach`. An inner goroutine borrows
the inner pool `I` with level 1 (`leadTimeMu`, `E.RD`: `WithRoot` and `LeaseRevoke`). (2026-12-08) For
`revokeExpiredLease` it lends its level 1 for its level 0 (`GoAttachSwap.lean`). The channel
`c` (capacity `maxPendingRevokes`) only bounds the pending revocations: a bag of `()` with `True`.
The error `LeaseRevoke` returns is only passed to `zap.Error` (no `fmt.Errorf` here).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__revokeExpiredLeases
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__GoAttach
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ensureLeadership
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__revokeExpiredLease
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__WithRoot
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn
public import Perennial.Proof.fmt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopChan
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachSwap
public import Perennial.Golang.Theory.Chan.Idioms.Bag
public import Perennial.Proof.fmt.Link
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

local instance srvRootCall_persistent (st : Loc) (RD : IProp GF) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : Persistent (srvRootCall st RD ctx cd) := by
  unfold srvRootCall; infer_instance

theorem EtcdServer.revokeExpiredLeases.wp_proof [HasExt reflectExt]
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hEL : EtcdServer.ensureLeadership.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hREL : EtcdServer.revokeExpiredLease.spec (GF := GF) (hG := hG))
    (hWR : auth.authStore.WithRoot.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hErr : zap.Error.spec (GF := GF) (hG := hG))
    (hW : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.revokeExpiredLeases.spec (GF := GF) (hG := hG) := by
  intro s γ ci cl TM E ρ v γr γg γcx rv SP ls PrW HkS TMs TMh
  -- (ledger "Amendment D1 revoke and reload certificate") any `HkS`: the fields' persistent conjuncts are taken
  -- one by one below (the hook's is not read)
  wp_start as ⟨Hf, #Hrf, #Hexp, #Hrvk, %Hpre, #Hsupport, Htok⟩
  obtain ⟨hlm, hlev⟩ := Hpre
  have hlevK : srvRevokeK ≤ threadBound GF := hlev
  have hRL : srvRevokesLeases E ρ := hlm
  -- the bundle's laws
  ihave %Hbnd30 := srvRevokeCtx_bound s E ρ γr γg $$ Hrvk
  ihave ⟨#Hreq, #Hrd⟩ := srvRevokeCtx_viewsM s E ρ γr γg $$ Hrvk
  -- `LeaseRevoke.spec`'s `srvAuthAt s E` (framed by its call's `iframe #`)
  ihave #Hauth := srvAuthAt_of_viewsM ρ.kv.au s E ρ γr $$ [$Hreq $Hrd]
  ihave #HrP := srvRevokeCtx_raftPool s E ρ γr γg $$ Hrvk
  ihave #Hcred := srvRevokeCtx_cred s E ρ γr γg $$ Hrvk
  ihave ⟨%ctx, %cd, #Hctxf, #Hctx, #Hlib, #Hspc, #Hcst, #HfromCtx, #Hinner⟩ := srvRevokeCtx_ctx s E ρ γr γg $$ Hrvk
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨#Hlgf, #Hlgnn, -, -, -, -, -, #Hlv, #Hlok, -, -, -, -, -, -, #Hmid, -, -, -, -, -, -,
    #Hlci⟩
  iunfold srvRunFieldsAt at Hrf
  icases Hrf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hgok, #Hlpc⟩
  ihave ⟨%sch, #Hsch, #Hstop⟩ := srvGoAttachOk_stopping s γg $$ Hgok
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hauthpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave ⟨%stl, #Hauf, #Hroot, #Hupdate⟩ : iprop(∃ stl : Loc,
      srvAuthStoreAddr s ↦□ auth.authIface stl ∗ srvRootCall stl E.RD ctx cd ∗
      □ (⌜ρ.kv.au = true⌝ -∗ ∀ id, depositAU ρ.kv id)) $$ []
  · iunfold srvExpirySupport at Hsupport
    icases Hsupport with (%hoff | ⟨#Hau, %stl, #Hst, #Hcall⟩)
    · ihave ⟨%stl, #Hauf, #HEn⟩ := srvRevokeCtx_withRoot s E ρ γr γg hoff $$ Hrvk
      iexists stl; iframe Hauf
      isplitr
      · iunfold srvRootCall
        iintro !> %Φ !> HRD HΦ
        iapply hWR stl E.RD (GoInterface.ok ctx) $$ [HRD] [HΦ]
        · iframe #; iframe HRD
        inext; iintro HRD
        iapply HΦ $$ %(ctx) [HRD]
        iframe #; iframe HRD
      iintro !> %hon; simp [hoff] at hon
    · iexists stl; iframe Hst
      isplitr
      · iapply Hcall $$ %ctx %cd Hctx HfromCtx Hinner
      iintro !> -; iexact Hau
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, ⟨-, -, -, ⟨%cnt, #Hcnt, #Hcnts⟩, -⟩⟩
  -- the caller's levels: 0, 1 (lent to `GoAttach`), 2 (`B`), the rest
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Ht1⟩
  icases (threadTokFrom_succ (GF := GF) 1 (by word)).1 $$ Ht1 with ⟨H1, Ht2⟩
  icases (threadTokFrom_succ (GF := GF) 2 (by word)).1 $$ Ht2 with ⟨H2, Ht3⟩
  wp_auto_lc 1
  imod srvRevokeCtx_outerBorrow s E ρ γr γg ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hlc1 Hrvk H2] with ⟨⟨Hwr, Hrdr⟩, HloanB⟩
  · iframe Hlc1 H2; iexact Hrvk
  ipersist s
  ipersist leases
  iapply wp_fupd
  wp_apply hGA s γg _ iprop(True) $$ [Hwr H1] as ⟨Hwr, H1⟩
  · iframe Hwr H1
    isplitr
    · itrivial
    -- the outer goroutine
    iintro !> %Φ' ⟨-, Hrun, Hfr⟩ HΦ'
    iapply wp_fupd
    icases (threadTokFrom_succ (GF := GF) 1 (by word)).1 $$ Hfr with ⟨G1, Gt2⟩
    icases (threadTokFrom_succ (GF := GF) 2 (by word)).1 $$ Gt2 with ⟨G2, Gt3⟩
    icases (threadTokFrom_succ (GF := GF) 3 (by word)).1 $$ Gt3 with ⟨G3, Gt4⟩
    wp_auto_lc 2
    imod srvRevokeCtx_outerBorrow s E ρ γr γg ⊤ (fun _ _ => CoPset.mem_full)
      $$ [Hlc1 Hrvk G2] with ⟨⟨Gwr, Grdr⟩, GloanB⟩
    · iframe Hlc1 G2; iexact Hrvk
    imod raftPool_borrowL (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc2 HrP G1]
      with ⟨Glr, GloanR⟩
    · iframe Hlc2 G1; iexact HrP
    wp_apply hLg s v.lg $$ [Glr] as ⟨#Hl, Glr⟩
    · iframe #; iframe Glr
    (try wp_auto)
    wp_apply hEL s E ρ γr 3 $$ [Glr Grdr G3] as %b ⟨Glr, Grdr, G3⟩
    · iframe #; iframe Glr Grdr G3
      ipureintro; left; rfl
    imod raftLoanL_giveBack (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [GloanR Glr]
      with G1
    · iframe
    ipersist lg
    -- the goroutine's exit: `B` given back, its levels recombined
    ihave Hexit : iprop(srvWgReaderAt s γg ∗ srvReadReader s γr ∗ srvRevokeOuterLoan s γr γg ∗
        levelTok 1 ∗ levelTok 3 ∗ threadTokFrom 4 ∗ goRunning γg -∗ |={⊤}=> Φ' #()) $$ [HΦ']
    · iintro ⟨Gwr, Grdr, GloanB, G1, G3, Gt4, Hrun⟩
      imod srvRevokeOuterLoan_giveBack s γr γg ⊤ (fun _ _ => CoPset.mem_full)
        $$ [GloanB Gwr Grdr] with G2
      · iframe GloanB Gwr Grdr
      imodintro
      iapply HΦ'
      iframe Hrun
      iapply (threadTokFrom_succ (GF := GF) 1 (by word)).2
      iframe G1
      iapply (threadTokFrom_succ (GF := GF) 2 (by word)).2
      iframe G2
      iapply (threadTokFrom_succ (GF := GF) 3 (by word)).2
      iframe
    cases b
    · -- not the leader: a warning, and the round ends
      (try wp_auto)
      wp_apply hMID s v.memberID $$ []
      · iexact Hmid
      wp_apply hU64 $$ [] as %fld -
      wp_apply wp_slice_literal (V := zap.zapcore.Field) [fld]
      isplitr
      · ipureintro; rfl
      iintro %fl ⟨-, -⟩
      (try wp_auto)
      wp_apply hW v.lg _ _ $$ []
      · iexact Hl
      (try wp_auto)
      iapply Hexit
      iframe
    -- the leader: one `GoAttach` per lease, at most `maxPendingRevokes` pending
    (try wp_auto)
    wp_apply (chan.wp_make2 (V := Unit) (W64 16)) as %ch %γc ⟨#Hch, %Hcap, Hoc⟩
    · ipureintro; decide
    imod start_bag (fun _ : Unit => iprop(True)) _ ch γc (by decide) $$ Hch Hoc with #Hbag
    (try wp_auto)
    ipersist c
    icases lease.expiredLeases_read _ ls $$ Hexp with ⟨%ps, #Hls, #Hps⟩
    ihave %Hlsl := ownSlice_len _ _ _ $$ Hls
    (try wp_auto)
    ihave IH : iprop(∃ (j : w64) (cl : Loc),
        "i" ∷ i_ptr ↦ j ∗ "curLease" ∷ curLease_ptr ↦ cl ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j⌝) $$ [i curLease]
    · iexists W64 0, _
      iframe i curLease
      ipureintro; decide
    wp_for IH
    wp_if_destruct
    · -- an iteration: wait for room in `c` (or the stop), then the lease's `GoAttach`
      have hjl : (sint.Z j).toNat < ps.length := by
        unfold sint.nat at Hlsl; word
      have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z ls.len := ⟨Hj, Hif⟩
      obtain ⟨p, Hp⟩ : ∃ p, ps[(sint.Z j).toNat]? = some p :=
        ⟨_, List.getElem?_eq_getElem hjl⟩
      ihave ⟨%Hpnn, %id, #Hid⟩ := BigSepL.bigSepL_lookup Hp $$ Hps
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply (lc := 2) wp_load_slice_index ls (sint.Z j) _ _ p Hj $$ [] as -
      · iframe #; ipureintro; exact Hp
      wp_apply_core chan.wp_select_blocking
      iapply BigAndL.bigAndL_cons.2
      isplit
      · simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc, ()
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        isplitr
        · iapply is_bag_is_chan $$ Hbag
        iapply bag_send_au γc ch (fun _ : Unit => iprop(True)) () _ $$ [$Hlc1 $Hlc2] Hbag []
        · itrivial
        inext
        (try wp_auto)
        -- `f(int64(curLease.ID))`: the inner goroutine
        ipersist lid
        wp_apply hGA s γg _ iprop(True) $$ [Gwr G1] as ⟨Gwr, G1⟩
        · iframe Gwr G1
          isplitr
          · itrivial
          iintro !> %Ψ ⟨-, Irun, Ifr⟩ HΨ
          iapply wp_fupd
          icases (threadTokFrom_succ (GF := GF) 1 (by word)).1 $$ Ifr with ⟨I1, It2⟩
          icases (threadTokFrom_succ (GF := GF) 2 (by word)).1 $$ It2 with ⟨I2, It3⟩
          wp_auto_lc 1
          imod srvRevokeCtx_innerBorrow s E ρ γr γg ⊤ (fun _ _ => CoPset.mem_full)
            $$ [Hlc1 Hrvk I2] with ⟨⟨Ilt, IRD⟩, IloanI⟩
          · iframe Hlc1 I2; iexact Hrvk
          wp_bind (App (Val _) (Val #(GoInterface.ok ctx)))
          iunfold srvRootCall at Hroot
          iapply Hroot $$ [IRD] [Irun HΨ I1 It3 Ilt IloanI]
          · iexact IRD
          inext
          iintro %out ⟨IRD, #Hout, #HoutLib, #HoutSpan, #HoutStart⟩
          (try wp_auto)
          ihave ⟨%tok, #Htk⟩ := auth.ctxToken_of_libCtxOk out $$ HoutLib
          ihave #HtokC : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok out) tok) $$ []
          · iintro !> -; iexact Htk
          -- (lease timing S5 stage B, 2026-12-06) the fork's `revokeExpiredLease(ctx, lid)`: the lease
          -- looked up again, and a `LeaseRevoke` tagged with the lessor's claim
          -- its level 0 (in the wait group) for its level 1, unused here, around the call
          -- (`GoAttachSwap.lean`; ledger 2026-12-08, ruling (4) corrected)
          iapply fupd_wp
          imod goAttach_lend0 s γg $$ [$Hgok $Irun $I1] with ⟨Ipend, I0⟩
          imodintro
          wp_apply (hREL s E ρ _ _ _ out cd tok id) $$ [Ilt IRD I0]
            as %err ⟨Ilt, IRD, I0, Hres⟩
          · isplitr
            · ipureintro; exact hRL
            isplitr
            · iintro %hon; iapply Hupdate $$ %hon %id
            iframe #; iframe Ilt IRD I0
            try (iintro !> %h; cases h)
          iapply fupd_wp
          imod goAttach_return0 s γg $$ [$Hgok $Ipend $I0] with ⟨Irun, I1⟩
          imodintro
          (try wp_auto)
          ihave Hdone : iprop(|={⊤}=> Ψ #()) $$ [HΨ Irun I1 It3 IloanI Ilt IRD]
          · imod srvRevokeInnerLoan_giveBack s E ⊤ (fun _ _ => CoPset.mem_full)
              $$ [IloanI Ilt IRD] with I2
            · iframe IloanI Ilt IRD
            imodintro
            iapply HΨ
            iframe Irun
            iapply (threadTokFrom_succ (GF := GF) 1 (by word)).2
            iframe I1
            iapply (threadTokFrom_succ (GF := GF) 2 (by word)).2
            iframe
          icases Hres with (%Herr | ⟨%Herr, -⟩)
          · -- revoked: the counter
            subst Herr
            (try wp_auto)
            ihave #Hcnts' := Hcnts
            iunfold go_etcd_io.etcd.server.v3.storage.mvcc.counterSpec at Hcnts'
            icases Hcnts' with ⟨#HInc, -⟩
            wp_apply HInc $$ []
            (try wp_auto)
            wp_apply (wp_bag_receive γc ch (fun _ : Unit => iprop(True))) $$ [] as %u -
            · iexact Hbag
            (try wp_auto)
            iexact Hdone
          · -- not revoked: a warning with the lease's id and the error
            have Hne := Herr
            cases err with
            | nil => exact absurd rfl Hne
            | ok ei =>
            (try wp_auto)
            wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.int64 #id]
            isplitr
            · ipureintro; rfl
            iintro %al ⟨Hal, -⟩
            (try wp_auto)
            -- `fmt.Sprintf("%016x", lid)` of an `int64`: Perennial's `fmt.wp_Sprintf`
            wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%016x"
              [.dir (some 16) _root_.Perennial.fmt.verb_x] _ _ _ (DFrac.own 1) (by fmt_encode)
              (by fmt_fits) (.int _ _ _ _ (.int64 id) .nil) $$ [$Hal] as %msg ⟨-, -⟩
            wp_apply hStr $$ [] as %f1 -
            wp_apply hErr $$ [] as %f2 -
            wp_apply wp_slice_literal (V := zap.zapcore.Field) [f1, f2]
            isplitr
            · ipureintro; rfl
            iintro %fl ⟨-, -⟩
            (try wp_auto)
            wp_apply hW v.lg _ _ $$ []
            · iexact Hl
            (try wp_auto)
            wp_apply (wp_bag_receive γc ch (fun _ : Unit => iprop(True))) $$ [] as %u -
            · iexact Hbag
            (try wp_auto)
            iexact Hdone
        (try wp_auto)
        wp_for_post
        iframe
        iexists j + W64 1, p
        iframe
        ipureintro; word
      iapply BigAndL.bigAndL_cons.2
      isplit
      · -- the server stops: the round ends
        simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sch, γg.ch
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply ownStopChan_is_chan $$ Hstop
        iapply stop_chan_receive _ _ _ _ _ $$ Hstop
        iintro ⟨-, -⟩
        (try wp_auto)
        wp_for_post
        iapply Hexit
        iframe
      iapply BigAndL.bigAndL_nil.2
      itrivial
    · -- the loop ends
      iapply Hexit
      iframe
  -- the caller: `B` given back, its token recombined
  imod srvRevokeOuterLoan_giveBack s γr γg ⊤ (fun _ _ => CoPset.mem_full)
    $$ [HloanB Hwr Hrdr] with H2
  · iframe HloanB Hwr Hrdr
  imodintro
  iapply HΦ
  iapply (threadTok_level0 (GF := GF)).2
  iframe H0
  iapply (threadTokFrom_succ (GF := GF) 1 (by word)).2
  iframe H1
  iapply (threadTokFrom_succ (GF := GF) 2 (by word)).2
  iframe

end proof

end EtcdGrove
end Perennial
