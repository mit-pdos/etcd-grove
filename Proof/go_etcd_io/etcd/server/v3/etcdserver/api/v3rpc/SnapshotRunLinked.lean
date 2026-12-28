/- The generated Maintenance/Snapshot stream handler under the server's
transparent interceptors and its final context-weakening interceptor.
Only calls that reach the handler borrow an open share and backend key. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotSlotsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotEntryLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotConnectionLinked
public import Proof.google_golang_org.grpc.InvGrpcRun

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb
open mvcc.api
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc
open go_etcd_io.etcd.cache.v3 (srvErrOk)
open go_etcd_io.etcd.server.v3.etcdserver.api
open go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Each transparent interceptor needs only True. The final interceptor
borrows the run's level-zero token and lends it to the handler. -/
private theorem interceptorTokens [GooseExts] {GF : BundledGFunctors} [AllG GF] [ThreadGS GF]
    (ics : List GoFunc) :
    levelTok (GF := GF) 0 ⊣⊢
      [∗list] R ∈ (ics.map fun _ => iprop(True)) ++ [levelTok 0], R := by
  induction ics with
  | nil => exact BigSepL.bigSepL_singleton.symm
  | cons ic ics ih =>
    simp only [List.map_cons, List.cons_append]
    constructor
    · iintro H
      iapply BigSepL.bigSepL_cons.2
      isplitl []
      · itrivial
      iapply ih.1 $$ H
    · iintro H
      icases BigSepL.bigSepL_cons.1 $$ H with ⟨-, H⟩
      iapply ih.2 $$ H

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [HasExt idIssueExt] [ThreadBoundLe GF (2 ^ 29)]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- For etcd's installed chain, take `ics = [im]` for the metrics interceptor
and `icW` for `newStreamInterceptor`. The handler uses levels 0 and 1 for
backend reads, 2 for auth and 4 for bemu and the share of the live flag, against which it holds a slot of the backend's
shares (`isEpochSlots`). A rejection before the handler returns the empty send
token, which rules out a nonempty successful response prefix. -/
theorem run_etcdServer (ms lg s : Loc) (d : mvcc.KBReal) (dq : DFrac) (γp : WTNames)
    (A : v3rpc.KVAns GF) (cid mid : w64) (qo : Qp)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}
      (App (Val (@! _root_.Perennial.crypto.sha256.New)) (Val #()))
      {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
          hashState h [] ∗ hashWriteFull h hashState ∗ hashSum h hashState digest }})
    (hdigest : ∀ bs, (digest bs).length = 32)
    (p aa : Loc) (E : apply.AEnv GF) (n : Nat)
    (γs : EpochNames) (HT : 6 ≤ threadBound GF)
    (ics : List GoFunc) (icW : GoFunc)
    (uics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface))
    (q pw ql pc pa : Loc) (hregs : v3rpc.serverRegsOk q pw ql pc pa p regs sregs) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        isPkgInit pkg_id.io ∗
        isPkgInit pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ms.[maintenanceServer, go!"lg"] ↦□ lg ∗ zapLoggerOk lg ∗ v3rpc.snapSlots ms ∗
        v3rpc.hdrIs (structFieldRef maintenanceServer go!"hdr" ms) s A cid mid ∗
        ms.[maintenanceServer, go!"bg"] ↦□
          (GoInterface.ok ⟨go.GoType.PointerType EtcdServer.ty, #s⟩) ∗
        srvBeRO d ∗ srvWTPool E γp ∗
        observedBackend d accept ∗
        v3rpc.amsIs p ms aa ∗ v3rpc.authAdminIs aa s E ∗ □ auth.authPubLbM E.authMode n ∗
        srvStreamInterceptorsOk ics (ics.map fun _ => iprop(True)) ∗
        srvStreamInterceptorWOk icW (levelTok 0) ∗
        srvRevokeBuilt s E ∗ srvVerPool s E ∗
        isEpochSlots E.γlv γs (callResources E d dq qo) ⊢
    grpcServesEnt uics (ics ++ [icW]) regs sregs snapshotPath (snapshotEntry accept digest) := by
  refine BI.entails_trans ?_ (serves_snapshot uics (ics ++ [icW]) regs sregs accept digest p
    q pw ql pc pa hregs)
  iintro ⟨#Hpb, #Hpkg, #Hbe, #Hsch, #Hio, #Hsrv, #Hlg, #Hok, #Hsem, #Hh, #Hbg, #Hro, #Hpool,
    #Hreg, #Hams, #Haa, #Hlb, #Hics, #HicW, #Hbuilt, #Hvpool, #Hslots⟩
  ihave ⟨%_, %γa, -, #HaPool⟩ := srvRevokeBuilt_runPools s E $$ Hbuilt
  iunfold srvVerPool at Hvpool
  icases Hvpool with ⟨%γv, %γg, -, #HvPool⟩
  ihave Hnz := mappedErrorsNonzero_of_init $$ Hpkg
  iunfold mappedErrorsNonzero at Hnz
  ihave #Hnz := Hnz
  unfold grpcStreamRunEndOk
  iintro !> %sg %Dn %ci %cd %st %info Hspec Htok Hlc - #Hraw Hr Hs Ha #Hinfo
  iunfold grpcStreamSpecAt at Hspec
  icases Hspec with ⟨%md, Hmd, Hd⟩
  iunfold snapshotSpec at Hd
  icases Hd with %hd
  subst Dn
  icases (threadTokBelowTop_levels01234 (GF := GF) HT).1 $$ Htok with ⟨H0, H1, H2, H3, H4, H5⟩
  ihave HRs := (interceptorTokens (GF := GF) ics).1 $$ H0
  iapply (srvStreamChainWP_of_okW iprop(True) ics (ics.map fun _ => iprop(True)) icW
    (levelTok 0) pbSnapshotRequestT pbSnapshotResponseT pbSnapshotRequestT_reg pbSnapshotResponseT_reg (fun _ _ => iprop(True))
    (delivery sg accept digest) sg ci cd
    (GoInterface.ok ⟨go.GoType.PointerType authMaintenanceServer.ty, #p⟩) st info
    (@! etcdserverpb._Maintenance_Snapshot_Handler) _)
  iframe Hics HicW HRs Hraw Hinfo
  isplit
  · iintro H0 %st' %ci' %cd' #Heq #Hw
    ihave #Hmd' := Heq $$ %md Hmd
    let Ra : IProp GF := iprop(srvLeadTimeReader s ∗ E.RD)
    let Rv : IProp GF := iprop((srvBemuReaderAt s E.γbe E.γlv ∗
      dghostVar E.γlv (DFrac.own lvPoolShare) false) ∗ srvWgReaderAt s γg)
    imod threadPool.borrowL srvRevokeInnerN 2 γa Ra ⊤ (fun _ _ => CoPset.mem_full)
      $$ [HaPool H2] with ⟨Har, Hal⟩
    · iframe; iframe #
    imod threadPool.borrowL srvVerN 4 γv Rv ⊤ (fun _ _ => CoPset.mem_full)
      $$ [HvPool H4] with ⟨Hvr, Hvl⟩
    · iframe; iframe #
    ihave Hboth : iprop(▷ (Ra ∗ Rv)) $$ [Har Hvr]
    · inext; iframe
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc Hboth with ⟨⟨Hlt, Hrd⟩, ⟨Hbr, Hlv⟩, Hwg⟩
    imod snapshot_slot_borrow E d dq qo γs $$ [Hlv] with ⟨⟨Hrt, Hkey⟩, Hsl⟩
    · iframe Hslots Hlv
    ihave HR : access s E d dq E.RD $$ [Hbr Hkey Hrd]
    · unfold access; iframe
    iapply wp_fupd
    wp_apply wp_snapshot_etcdServer ms lg s d dq γp A cid mid qo accept digest hashState hNew
      hdigest p aa E n sg ci' cd' st' md $$ [H0 H1 Hrt HR Hr Hs Ha]
      as %err ⟨#He, ⟨⟨H0, H1⟩, Hrt, HR⟩, Hend⟩
    · iframe H0 H1 Hrt HR Hmd' Hr Hs Ha; iframe #
    iunfold access at HR
    icases HR with ⟨Hbr, Hkey, Hrd⟩
    imod snapshot_slot_giveBack E d dq qo γs $$ [Hrt Hkey Hsl] with Hlv
    · unfold callResources; iframe Hslots Hrt Hkey Hsl
    imod threadPool.giveBackL srvVerN 4 γv Rv ⊤ (fun _ _ => CoPset.mem_full)
      $$ [HvPool Hvl Hbr Hlv Hwg] with H4
    · unfold Rv; iframe HvPool Hvl Hbr Hlv Hwg
    imod threadPool.giveBackL srvRevokeInnerN 2 γa Ra ⊤ (fun _ _ => CoPset.mem_full)
      $$ [HaPool Hal Hlt Hrd] with H2
    · unfold Ra; iframe HaPool Hal Hlt Hrd
    imodintro
    iexists err
    isplitr
    · ipureintro; rfl
    iframe He H0
    iintro HRs
    ihave H0 := (interceptorTokens (GF := GF) ics).2 $$ HRs
    iexists err
    isplitr
    · ipureintro; rfl
    unfold callerSupplied
    iframe He
    isplitl [H0 H1 H2 H3 H4 H5]
    · iapply (threadTokBelowTop_levels01234 (GF := GF) HT).2
      iframe
    ihave Hclose := handler_close sg cid mid accept digest err $$ [Hend]
    · unfold mappedErrorsNonzero; iframe Hnz Hend
    isimp only [srvSendTok] at Hclose
    isimp only [srvSendTok]
    icases Hclose with (He | ⟨He, %xs, Hs, #Hdone⟩)
    · ileft; iexact He
    iright; iframe He
    iexists xs
    iframe Hs
    iintro !>
    unfold downloaded
    iexists cid, mid
    iexact Hdone
  · iintro HRs %err %hne #He
    ihave H0 := (interceptorTokens (GF := GF) ics).2 $$ HRs
    iexists err
    isplitr
    · ipureintro; rfl
    unfold callerSupplied
    iframe He
    isplitl [H0 H1 H2 H3 H4 H5]
    · iapply (threadTokBelowTop_levels01234 (GF := GF) HT).2
      iframe
    ileft
    iframe %hne
    ileft
    iexact Hs

end Perennial.EtcdGrove.backend.SnapshotPipe
